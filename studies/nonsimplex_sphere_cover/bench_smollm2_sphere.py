"""Offline, single-threaded attention and reconstruction measurements."""
import ctypes as ct
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import sys
from itertools import combinations, product

if os.environ.get("CUDA_VISIBLE_DEVICES") != "" or os.environ.get("HF_HUB_OFFLINE") != "1":
    raise SystemExit("Set CUDA_VISIBLE_DEVICES='' HF_HUB_OFFLINE=1")
for env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"

import numpy as np
from tokenizers import Tokenizer

TAU = 1292 / 5473
LAYERS = (0, 14, 29)
SHA256 = {
    "model.safetensors": "80521b40281d6ce74e35c9282c22539e75aa0ac8578892b2a59955ef78d55da1",
    "tokenizer.json": "9ca9acddb6525a194ec8ac7a87f24fbba7232a9a15ffa1af0c1224fcd888e47c",
    "config.json": "1d556eab73b69c7f11f64c557a2f9c6f440bd4c6b89bb2584a6b498c92603843",
}
PROMPT = """On the table are eight glass beads, a folded map and a compass.
Mira is planning a route between the villages shown on the map. Each path is
marked with the distance in kilometres and a small symbol showing whether the
path is open in winter. At the first junction she turns towards the river.
By dusk she needs to cross two bridges and reach the old mill. The first
bridge is three kilometres upstream. The second is another five kilometres
away, along a path that follows the edge of a forest. To keep track of time,
Mira moves one bead into her pocket at the end of each kilometre. How many
beads will she still have in her hand when she reaches the second bridge?"""

lib = ct.CDLL(str(Path(__file__).resolve().parent / "build/quant.so"))
f32 = np.ctypeslib.ndpointer(np.float32, flags="C_CONTIGUOUS")
u8 = np.ctypeslib.ndpointer(np.uint8, flags="C_CONTIGUOUS")
lib.antipodal_encode.argtypes = [f32, ct.c_size_t, ct.c_uint, ct.c_int, ct.c_int, u8]
lib.antipodal_decode.argtypes = [u8, ct.c_size_t, ct.c_uint, ct.c_int, f32]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_cells():
    """Probe interiors of all ordered cones, including a crossed facet."""
    points, expected = [], []
    for signs in product((-1, 1), repeat=4):
        e = math.prod(signs) * np.array([1, 1, -1, -1])
        w = 1 + TAU * e
        for k in range(4):
            b, p = np.ones(4), np.ones(4)
            b[k], b[k ^ 1] = (.72, 1.48) if e[k] > 0 else (.32, .68 + TAU)
            p[k], p[k ^ 1] = .06 * e[k], 1.25
            for i, j in combinations([t for t in range(4) if t != k], 2):
                for winner in (i, j):
                    r = np.zeros(4)
                    r[i] = r[j] = 1
                    r[winner] += .5
                    for inside in (w + 2*b + r, b + 10*p + r):
                        points.append(inside * signs)
                        expected.append(2*winner + (signs[winner] < 0))
    four = np.array(points, dtype="f")
    for x, offset in ((four, 0), (np.hstack((four, four/2)), 0),
                      (np.hstack((four/2, four)), 8)):
        ids = np.empty(len(x), dtype=np.uint8)
        require(lib.antipodal_encode(x, len(x), x.shape[1], 1, 0, ids), "missing cone")
        require(np.array_equal(ids, np.array(expected) + offset), "incorrect cone label")


def inputs():
    cache = Path(os.environ["SMOLLM2_DIR"])
    for name, sha in SHA256.items():
        with (cache / name).open("rb") as stream:
            require(hashlib.file_digest(stream, "sha256").hexdigest() == sha, name)
    tokenizer = Tokenizer.from_file(str(cache / "tokenizer.json"))
    tokens = tokenizer.encode(PROMPT, add_special_tokens=False).ids[:128]
    require(len(tokens) == 128, "short prompt")
    model = cache / "model.safetensors"
    with model.open("rb") as stream:
        metadata = json.loads(stream.read(int.from_bytes(stream.read(8), "little")))
        start = stream.tell()

    def read(name):
        info = metadata[name + ".weight"]
        require(info["dtype"] == "BF16", name)
        data = np.memmap(model, dtype="<u2", mode="r", shape=tuple(info["shape"]),
                         offset=start + info["data_offsets"][0])
        return (data.astype("<u4") << 16).view("<f4")

    return read, tokens


def rope(x, heads):
    phase = np.outer(np.arange(len(x)), 100000. ** (-np.arange(32) / 32))
    c, s = np.cos(phase).astype("f"), np.sin(phase).astype("f")
    left, right = np.split(x.reshape(-1, heads, 64).transpose(1, 0, 2), 2, axis=-1)
    return np.concatenate((left*c - right*s, right*c + left*s), axis=-1)


def attention(q, k, v):
    scores = q.astype("d") @ k.repeat(3, axis=0).swapaxes(-1, -2) / 8
    scores[:, *np.triu_indices(q.shape[1], 1)] = -1e30
    scores -= scores.max(axis=-1, keepdims=True)
    logp = scores - np.log(np.exp(scores).sum(axis=-1, keepdims=True))
    out = np.exp(logp) @ v.repeat(3, axis=0)
    return logp, out.transpose(1, 0, 2).reshape(-1, 576)


def capture(read, tokens):
    # Llama prefill. Every layer consumes the original, uncompressed state.
    x = read("model.embed_tokens")[tokens]
    for layer in range(30):
        prefix = f"model.layers.{layer}."

        def rms(name):
            scale = np.sqrt(np.mean(x*x, axis=1, keepdims=True) + 1e-5)
            return x / scale * read(prefix + name + "_layernorm")

        attn = prefix + "self_attn."
        mlp = prefix + "mlp."
        w = {p: read(attn + p) for p in ("q_proj", "k_proj", "v_proj", "o_proj")}
        w["down_proj"] = read(mlp + "down_proj")
        h = rms("input")
        q = rope(h @ w["q_proj"].T, 9)
        k = rope(h @ w["k_proj"].T, 3)
        v = (h @ w["v_proj"].T).reshape(-1, 3, 64).transpose(1, 0, 2)
        logp, out = attention(q, k, v)
        if layer in LAYERS:
            yield w, h, q, k, v, logp, out
        x += out.astype("f") @ w["o_proj"].T
        z = rms("post_attention")
        gate = z @ read(mlp + "gate_proj").T
        z = (z @ read(mlp + "up_proj").T) * (gate / (1 + np.exp(-gate)))
        x += z @ w["down_proj"].T
        require(np.isfinite(x).all(), "non-finite state")


def codebooks(m):
    roots = []
    for i, j in combinations(range(m), 2):
        for a, b in product((-1, 1), repeat=2):
            x = np.zeros(m)
            x[i], x[j] = a, b
            roots.append(x)
    if m == 8:
        roots.extend(np.array(s) / 2 for s in product((-1, 1), repeat=8)
                     if math.prod(s) == 1)
    # The columns of this Helmert matrix span the zero-sum subspace.
    simplex = np.zeros((m+1, m))
    for j in range(m):
        simplex[:j+1, j] = 1
        simplex[j+1, j] = -j-1
    simplex /= np.linalg.norm(simplex, axis=0)
    gaussian = np.random.default_rng(2026 + m).normal(size=(2*m, m))

    def unit(x):
        return (x / np.linalg.norm(x, axis=1, keepdims=True)).astype("f")

    return {"simplex": unit(simplex), "D4" if m == 4 else "E8": unit(np.array(roots)),
            "gaussian": unit(gaussian)}


def layout(radix, block_bits):
    id_bits = (radix**4 - 1).bit_length()
    base, extra = divmod(4*block_bits - id_bits, 4)
    return [id_bits] + [base + (j < extra) for j in range(4)]


def packet(ids, norm, radix, block_bits):
    """Pack four radix digits and four unsigned e5 norms, then unpack."""
    widths = layout(radix, block_bits)
    digits = ids.astype(np.uint32).reshape(-1, 4)
    code = np.zeros(len(digits), dtype=np.uint32)
    for column in digits.T[::-1]:
        code = code * radix + column
    # Five exponent bits, bias 15, subnormals, all exponents finite.
    x = norm.reshape(-1, 4).astype("d")
    frac = np.array(widths[1:], dtype=np.int32) - 5
    e = np.where(x == 0, -14, np.maximum(np.frexp(x)[1] - 1, -14))
    encoded = ((e+14) << frac) + np.rint(np.ldexp(x, frac-e)).astype(np.int32)
    require((encoded < (32 << frac)).all(), "norm overflow")
    values = [code, *encoded.T]
    shifts = np.arange(max(widths), dtype=np.uint32)
    bits = np.hstack([(val.astype(np.uint32)[:, None] >> shifts[:width]) & 1
                      for val, width in zip(values, widths)])
    buffer = np.packbits(bits)
    require(8 * len(buffer) == len(ids) * block_bits, "rate mismatch")
    fields = np.split(np.unpackbits(buffer).reshape(bits.shape), np.cumsum(widths[:-1]), axis=1)
    head, *tail = [field @ (1 << shifts[:field.shape[1]]) for field in fields]
    for j in range(4):
        head, digits[:, j] = np.divmod(head, radix)
    decoded = digits.ravel().astype(np.uint8)
    require(np.array_equal(ids, decoded), "direction packing failed")
    words = np.stack(tail, axis=1).astype(np.int32)
    e = np.maximum((words >> frac) - 15, -14)
    scales = np.ldexp(words - ((e+14) << frac), e-frac).reshape(-1, 1)
    return decoded, scales.astype("f")


def quantize(data, m, method, block_bits, books):
    x = np.ascontiguousarray(data.reshape(-1, m))
    norm = np.linalg.norm(x, axis=1)
    if method in books:
        book = books[method]
        ids = np.empty(len(x), dtype=np.uint8)
        for i in range(0, len(x), 4096):
            ids[i:i+4096] = (x[i:i+4096] @ book.T).argmax(axis=1)
        decoded, scale = packet(ids, norm, len(book), block_bits)
        y = book[decoded]
    else:
        deformed = method.startswith("cover")
        refine = method.endswith("2")
        ids = np.empty(len(x), dtype=np.uint8)
        require(lib.antipodal_encode(x, len(x), m, deformed, refine, ids), "encoder failed")
        radix = (2*m) ** (1 + refine)
        decoded, scale = packet(ids, norm, radix, block_bits)
        y = np.empty_like(x)
        require(lib.antipodal_decode(decoded, len(x), m, refine, y), "decoder failed")
    return (scale * y).reshape(data.shape)


def round_metric(x):
    return float(f"{x:.9g}")


def metrics(pairs, m):
    x, y = (np.concatenate([a.reshape(-1, m) for a in group]).astype("d")
            for group in zip(*pairs))
    nx = np.linalg.norm(x, axis=1)
    ny = np.linalg.norm(y, axis=1)
    require((nx > 0).all() and (ny > 0).all(), "zero vectors")
    cos = np.sum(x*y, axis=1) / (nx*ny)
    err = np.sqrt(np.maximum(0., 2-2*cos))
    return dict(blocks=len(x), cosine=round_metric(cos.mean()),
                mse=round_metric(np.mean((x-y)**2)),
                p999=round_metric(np.quantile(err, .999)), maximum=round_metric(err.max()))


def measure(layers, m, method, block_bits, books):
    grouped = {"weights": [], "keys": [], "values": []}
    losses = []

    def quant(x, group):
        z = quantize(x, m, method, block_bits, books)
        grouped[group].append((x, z))
        return z

    for w, h, q, k, v, logp, out in layers:
        def loss(q2, k2, v2):
            logq, out2 = attention(q2, k2, v2)
            kl = (np.exp(logp) * (logp - logq)).sum(axis=-1).mean()
            return kl, np.mean((out-out2)**2)

        wq = {p: quant(a, "weights") for p, a in w.items()}
        qw = rope(h @ wq["q_proj"].T, 9)
        kw = rope(h @ wq["k_proj"].T, 3)
        vw = (h @ wq["v_proj"].T).reshape(-1, 3, 64).transpose(1, 0, 2)
        losses.append((*loss(qw, kw, vw), *loss(q, quant(k, "keys"), quant(v, "values"))))
    result = {key: metrics(items, m) for key, items in grouped.items()}
    names = ("projection_kl", "projection_output_mse", "cache_kl", "cache_output_mse")
    result["attention"] = dict(zip(names, map(round_metric, np.mean(losses, axis=0))))
    return result


def main():
    check_cells()
    read, tokens = inputs()
    layers = list(capture(read, tokens))
    results = []
    for m in (4, 8):
        books = codebooks(m)
        base = ["axis", "cover"]
        rates = [(8 + (2*m-1).bit_length(), base), (3*m, base + ["axis2", "cover2", *books])]
        for block_bits, methods in rates:
            for name in methods:
                radix = len(books[name]) if name in books else (2*m) ** (1 + name.endswith("2"))
                record = dict(m=m, method=name, bpe=block_bits/m, radix=radix,
                              packet_widths=layout(radix, block_bits))
                record.update(measure(layers, m, name, block_bits, books))
                results.append(record)
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"Peak RSS {peak} KiB", file=sys.stderr)
    require(peak < 1.3 * 2**20, "RSS exceeded")
    receipt = dict(model="HuggingFaceTB/SmolLM2-135M", sha256=SHA256, tokens=len(tokens),
                   prompt_ids_sha256=hashlib.sha256(np.array(tokens, dtype="<i4")).hexdigest(),
                   layers=LAYERS, tau="1292/5473", results=results)
    print(json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
