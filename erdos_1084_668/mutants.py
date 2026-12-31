"""Single algebraic changes to the proof programs. Only a failed check counts."""

import json
from pathlib import Path

CASES = [
    ("three", "certificate", (), "147, 250", "157, 250"),
    ("three", "certificate", (), "817, 1000", "810, 1000"),
    ("three", "certificate", (), "661, 100000", "660, 100000"),
    ("three", "certificate", (), "5 else 8", "5 else 7"),
    ("three", "certificate", (), "119, 2000", "118, 2000"),
    ("three", "certificate", (), "7547, 10000", "7700, 10000"),
    ("contact", "four", (), "29, 50", "28, 50"),
    ("contact", "four", (), "1463,", "1490,"),
    ("contact", "four", (), "min(12, k-1)", "k-1"),
    ("contact", "harmonic", (8,), "1153, 1000", "1152, 1000"),
    ("contact", "harmonic", (24,), "1295, 1000", "1294, 1000"),
    ("contact", "harmonic", (24,), "k+d-2)/(2*k", "k+d-1)/(2*k"),
    ("contact", "harmonic", (8,), "71667, 86016", "72000, 86016"),
    ("lattices", "ball", (8,), "sum(v) % 4", "sum(v) % 8"),
    ("lattices", "codewords", (), "6, 7, 9, 11", "6, 7, 10, 11"),
    ("classify", "classify", (), "a*a + a*b + b*b", "a*a - a*b + b*b"),
    ("classify", "classify", (), "a*c - b*d", "a*c + b*d"),
    ("classify", "classify", (), "t, s, 18", "t, s, 19"),
    ("extensions", "sweep", (), "6*(b*c-a*d)", "5*(b*c-a*d)"),
    ("extensions", "sweep", (), "1, -12, 3", "1, -11, 3"),
]


def kill():
    rejected = []
    for mod, fn, args, old, new in CASES:
        path = Path(__file__).with_name(mod + ".py")
        code = path.read_text(encoding="utf-8")
        if code.count(old) != 1:
            raise AssertionError(("mutation site", old))
        env = {"__name__": mod, "__file__": str(path)}
        exec(compile(code.replace(old, new), str(path), "exec"), env)
        try:
            env[fn](*args)
        except AssertionError as err:
            rejected.append([mod, old, new, str(err)])
        else:
            raise AssertionError(("survived", mod, old, new))
    return rejected


if __name__ == "__main__":
    print(json.dumps(kill()))
