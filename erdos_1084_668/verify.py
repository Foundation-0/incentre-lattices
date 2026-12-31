"""Produce the certificate on standard output. Run all files with the caller's flags."""

import ast
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODES = ["-I", "-B"] + ["-O"]*sys.flags.optimize
if sys.warnoptions:
    MODES += ["-W", "error"]


def execute(filename, payload=None):
    proc = subprocess.run([sys.executable, *MODES, HERE/filename],
                          input=None if payload is None else json.dumps(payload),
                          text=True, stdout=subprocess.PIPE, check=True)
    return json.loads(proc.stdout)


def main():
    paths = sorted(HERE.glob("*.py"))
    for path in paths:
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if isinstance(node, ast.Assert) or (isinstance(node, ast.Constant)
                                                and isinstance(node.value, (float, complex))):
                raise AssertionError((path.name, node.lineno))
    data = {"bounds": {"3": execute("three.py"), **execute("contact.py")},
            "lattices": execute("lattices.py"), "plane": execute("classify.py")}
    data["extensions"] = execute("extensions.py")
    replay = execute("oracle.py", data)
    # Count only explicitly metered comparisons, not every internal consistency test.
    tests = replay["comparisons"] + data["bounds"]["3"]["checks"] + len(paths)
    data["oracle"] = replay
    data["mutants"] = execute("mutants.py")
    data["checks"] = tests + len(data["mutants"])
    print(json.dumps(data, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
