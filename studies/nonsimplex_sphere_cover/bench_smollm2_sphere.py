"""Offline SmolLM2 reconstruction, attention and teacher-forced cache benchmark."""
import ctypes as ct
from dataclasses import dataclass
import hashlib
from itertools import combinations, product
import json
import math
import os
from pathlib import Path
import resource
from statistics import median
import sys
from time import perf_counter_ns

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
WIKI_REVISION = "b08601e04326c79dfdd32d625aee71d232d685c3"
WIKI_SHA256 = "5f1bea067869d04849c0f975a2b29c4ff47d867f484f5010ea5e861eab246d91"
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
kv_args = [ct.c_size_t, ct.c_int, ct.c_int, ct.c_int, ct.c_void_p]
lib.kv_encode.argtypes = [f32, *kv_args, u8]
lib.kv_decode.argtypes = [u8, *kv_args, f32]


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


def evaluation_tokens(tokenizer):
    import pyarrow.parquet as pq

    default = (Path(os.environ.get("HF_HOME", Path.home() / ".cache/huggingface"))
               / "hub/datasets--Salesforce--wikitext/snapshots" / WIKI_REVISION
               / "wikitext-2-raw-v1/test-00000-of-00001.parquet")
    path = Path(os.environ.get("WIKITEXT_TEST", default))
    with path.open("rb") as source:
        require(hashlib.file_digest(source, "sha256").hexdigest() == WIKI_SHA256, "test file")
    with pq.ParquetFile(path) as source:
        batch = next(source.iter_batches(batch_size=64, columns=["text"], use_threads=False))
        text = "".join(batch["text"].to_pylist())
    ids = tokenizer.encode(text, add_special_tokens=False).ids[:513]
    require(len(ids) == 513, "short test slice")
    return ids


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

    return read, tokens, evaluation_tokens(tokenizer)


def rope(x, heads):
    phase = np.outer(np.arange(len(x)), 100000. ** (-np.arange(32) / 32))
    c, s = np.cos(phase).astype("f"), np.sin(phase).astype("f")
    left, right = np.split(x.reshape(-1, heads, 64).transpose(1, 0, 2), 2, axis=-1)
    return np.concatenate((left*c - right*s, right*c + left*s), axis=-1)


def attention(q, k, v, keep_logp=True):
    scores = q.astype("d") @ k.repeat(3, axis=0).swapaxes(-1, -2) / 8
    scores[:, *np.triu_indices(q.shape[1], 1)] = -1e30
    scores -= scores.max(axis=-1, keepdims=True)
    if keep_logp:
        logp = scores - np.log(np.exp(scores).sum(axis=-1, keepdims=True))
        probs = np.exp(logp)
    else:
        logp = None
        probs = np.exp(scores, out=scores)
        probs /= probs.sum(axis=-1, keepdims=True)
    out = probs @ v.repeat(3, axis=0)
    return logp, out.transpose(1, 0, 2).reshape(-1, 576)


def channels(x):
    """(head, token, lane) to one contiguous 192-channel row per token."""
    return np.ascontiguousarray(x.transpose(1, 0, 2).reshape(-1, 192))


def forward(read, tokens, capture=None, codec=None, biases=None):
    """Causal prefill. Quantize both cache tensors before every attention."""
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
        if capture is not None:
            biases.append(tuple(channels(a).mean(axis=0, dtype="d").astype("f") for a in (k, v)))
        if codec is not None:
            k, v = codec.cache(k, v, biases[layer])
        logp, out = attention(q, k, v, keep_logp=capture is not None)
        if capture is not None and layer in LAYERS:
            capture.append((w, h, q, k, v, logp, out))
        x += out.astype("f") @ w["o_proj"].T
        z = rms("post_attention")
        gate = z @ read(mlp + "gate_proj").T
        z = (z @ read(mlp + "up_proj").T) * (gate / (1 + np.exp(-gate)))
        x += z @ w["down_proj"].T
        require(np.isfinite(x).all(), "non-finite state")
    x /= np.sqrt(np.mean(x*x, axis=1, keepdims=True) + 1e-5)
    return x * read("model.norm")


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


def attention_loss(logp, out, queries, keys, values):
    logq, out2 = attention(queries, keys, values)
    kl = (np.exp(logp) * (logp - logq)).sum(axis=-1).mean()
    return kl, np.mean((out-out2)**2)


def averaged_losses(losses):
    names = ("projection_kl", "projection_output_mse", "cache_kl", "cache_output_mse")
    return dict(zip(names, map(round_metric, np.mean(losses, axis=0))))


def measure(layers, m, method, block_bits, books):
    grouped = {"weights": [], "keys": [], "values": []}
    losses = []

    def quant(x, group):
        z = quantize(x, m, method, block_bits, books)
        grouped[group].append((x, z))
        return z

    for w, h, q, k, v, logp, out in layers:
        wq = {p: quant(a, "weights") for p, a in w.items()}
        qw = rope(h @ wq["q_proj"].T, 9)
        kw = rope(h @ wq["k_proj"].T, 3)
        vw = (h @ wq["v_proj"].T).reshape(-1, 3, 64).transpose(1, 0, 2)
        losses.append((*attention_loss(logp, out, qw, kw, vw),
                       *attention_loss(logp, out, q, quant(k, "keys"), quant(v, "values"))))
    result = {key: metrics(items, m) for key, items in grouped.items()}
    result["attention"] = averaged_losses(losses)
    return result


def legacy(layers):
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
    return results


METHODS = ("axis8", "cover", "cube16", "parity16", "oct_crown16", "D4_24", "E8_240")
TRANSFORMS = ("raw", "chad64", "gt_thorp192")


@dataclass(frozen=True)
class Codec:
    method: str
    transform: str
    bits_per_four: int

    @property
    def name(self):
        return self.transform + "_" + self.method

    @property
    def row_bytes(self):
        return (192 // 4) * self.bits_per_four // 8

    def packet(self, x, bias):
        require(x.dtype == np.float32 and x.ndim == 2 and x.shape[1] == 192, "KV shape")
        if bias is not None:
            require(bias.dtype == np.float32 and bias.shape == (192,) and
                    bias.flags.c_contiguous, "bias layout")
        args = (len(x), METHODS.index(self.method), TRANSFORMS.index(self.transform),
                self.bits_per_four, None if bias is None else bias.ctypes.data)
        buf = np.empty((len(x), self.row_bytes), dtype=np.uint8)
        require(buf.nbytes * 8 == x.size * self.bits_per_four // 4, "payload size")
        return args, buf

    def reconstruct(self, x, bias=None):
        args, buf = self.packet(x, bias)
        y = np.empty_like(x)
        require(lib.kv_encode(x, *args, buf), "encode " + self.name)
        require(lib.kv_decode(buf, *args, y), "decode " + self.name)
        return y

    def cache(self, k, v, biases):
        def roundtrip(x, bias):
            y = self.reconstruct(channels(x), None if self.transform == "raw" else bias)
            return y.reshape(-1, 3, 64).transpose(1, 0, 2)

        return roundtrip(k, biases[0]), roundtrip(v, biases[1])

    def timing(self, keys, bias):
        x = channels(keys)
        args, buf = self.packet(x, None if self.transform == "raw" else bias)
        y = np.empty_like(x)
        encode, decode = [], []
        for _ in range(12):
            start = perf_counter_ns()
            ok1 = lib.kv_encode(x, *args, buf)
            middle = perf_counter_ns()
            ok2 = lib.kv_decode(buf, *args, y)
            end = perf_counter_ns()
            require(ok1 and ok2, "timed roundtrip")
            encode.append((middle-start)/x.size)
            decode.append((end-middle)/x.size)
        # A later token in a batched call must never alter the first packet.
        one, first = self.packet(x[:1], None if self.transform == "raw" else bias)
        require(lib.kv_encode(x[:1], *one, first) and np.array_equal(first, buf[:1]),
                "context-dependent packet")
        print(f"{self.bits_per_four/4:g} {self.name} ns/scalar "
              f"encode {median(encode[1:]):.2f} decode {median(decode[1:]):.2f}", file=sys.stderr)


def codecs():
    for bits in (9, 12):
        for name in ("axis8", "cover", "oct_crown16"):
            yield Codec(name, "raw", bits)
        for transform in ("chad64", "gt_thorp192"):
            for name in METHODS:
                if name == "cover" or (bits == 9 and name in ("D4_24", "E8_240")):
                    continue
                yield Codec(name, transform, bits)


def diagnostics(codec, layers, biases):
    """Local effects at fixed inputs, without propagating previous errors."""
    results = []
    for layer, (w, h, q, k, v, logp, out) in zip(LAYERS, layers, strict=True):
        def projected(p):
            weight = w[p + "_proj"]
            recon = codec.reconstruct(weight.reshape(-1, 192))
            return h @ recon.reshape(weight.shape).T

        qw = rope(projected("q"), 9)
        kw = rope(projected("k"), 3)
        vw = projected("v").reshape(-1, 3, 64).transpose(1, 0, 2)
        results.append((*attention_loss(logp, out, qw, kw, vw),
                        *attention_loss(logp, out, q, *codec.cache(k, v, biases[layer]))))
    return averaged_losses(results)


def language_metrics(read, hidden, targets, reference=None):
    # Tied embedding head. Keep only reference FP32 logits across trials.
    logits = hidden @ read("model.embed_tokens").T
    require(np.isfinite(logits).all(), "non-finite logits")
    if reference is None:
        reference = logits

    def log_softmax(x):
        shifted = x.astype("d") - x.max(axis=1, keepdims=True)
        return shifted - np.log(np.exp(shifted).sum(axis=1, keepdims=True))

    nll, kl = 0., 0.
    for i in range(0, len(targets), 32):
        logp = log_softmax(reference[i:i+32])
        logq = log_softmax(logits[i:i+32])
        nll -= logq[np.arange(len(logq)), targets[i:i+32]].sum()
        kl += (np.exp(logp) * (logp - logq)).sum()
    same = int(np.count_nonzero(reference.argmax(axis=1) == logits.argmax(axis=1)))
    scores = dict(ppl=round_metric(math.exp(nll/len(targets))),
                  logit_kl=round_metric(kl/len(targets)), top1_matches=same,
                  top1_agreement=round_metric(same/len(targets)))
    return scores, reference


def digest(ids):
    return hashlib.sha256(np.array(ids, dtype="<i4")).hexdigest()


def main():
    check_cells()
    read, prompt, test = inputs()
    layers, biases = [], []
    forward(read, prompt, capture=layers, biases=biases)
    results = legacy(layers)
    hidden = forward(read, test[:-1])
    base, reference = language_metrics(read, hidden, test[1:])
    require(base["logit_kl"] == 0 and base["top1_agreement"] == 1, "identity trial")
    runs = []
    for codec in codecs():
        codec.timing(layers[1][3], biases[14][0])
        local = diagnostics(codec, layers, biases)
        hidden = forward(read, test[:-1], codec=codec, biases=biases)
        scores, _ = language_metrics(read, hidden, test[1:], reference)
        runs.append(dict(method=codec.name, bpe=codec.bits_per_four/4,
                         bytes_per_tensor_row=codec.row_bytes, attention=local, **scores))
    peak = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    print(f"Peak RSS {peak} KiB", file=sys.stderr)
    require(peak < 2**20, "RSS exceeded")
    evaluation = dict(test="WikiText-2 raw", revision=WIKI_REVISION, sha256=WIKI_SHA256,
                      test_ids_sha256=digest(test), predictions=len(test)-1, layers=30,
                      fixed_bias_bytes=sum(y.nbytes for x in biases for y in x),
                      uncompressed=base, results=runs)
    receipt = dict(model="HuggingFaceTB/SmolLM2-135M", sha256=SHA256, tokens=len(prompt),
                   prompt_ids_sha256=digest(prompt), layers=LAYERS, tau="1292/5473",
                   results=results, evaluation=evaluation)
    print(json.dumps(receipt, indent=2, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()
