#!/usr/bin/env python3
"""Reproduce scalar certificates for internally heated convection.
Version 1.00 · 2026-12-12 · integrity, exact arithmetic and invalid-input controls.
"""
import argparse
import hashlib
import json
from pathlib import Path
from random import Random
import sys


def manifest_check(folder):
    names = ("README.md", "audit.py", "check.py", "replay.py", "requirements.txt",
             "search.py", "weights.json")
    lines = []
    for name in names:
        path = folder / name
        if path.is_symlink() or not path.is_file():
            raise ValueError("expected a regular file: " + name)
        lines.append(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + name)
    if (folder / "SHA256SUMS").read_text(encoding="ascii").splitlines() != lines:
        raise ValueError("SHA256SUMS mismatch")
    print("PASS SHA-256 for all seven payload files")


def controls(check, samples):
    rng = Random(20261212)
    for sample in samples:
        check.check_mean(sample)
        mutants = ((dict(sample, c=str(rng.randint(100, 500))), "failed mean inequality"),
                   (dict(sample, cheb=[0]*8), "zero profile"),
                   (dict(sample, R=100000, h="1000"), "overlapping layers"))
        for mutant, reason in mutants:
            try:
                check.check_mean(mutant)
            except ArithmeticError as error:
                if not str(error).startswith(reason):
                    raise
            else:
                raise ArithmeticError("invalid sample accepted: " + reason)
    print("PASS 10 valid profiles and 30 rejected variants (seed 20261212)")


def run(folder):
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(folder))
    import check
    import audit
    import flint
    print("Python", sys.version.split()[0], "python-flint", flint.__version__)
    flint.ctx.prec = 192
    source = folder / "weights.json"
    check.test()
    controls(check, json.loads(source.read_text(encoding="utf-8")))
    audit.clamped()
    audit.dual_integrals()
    audit.split_constants()
    audit.all_scales()
    check.run_check(source)
    print("PASS all scalar certificates and controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true", help="same full verification as the default")
    parser.add_argument("--integrity-only", action="store_true", help="verify SHA-256 only")
    options = parser.parse_args()
    folder = Path(__file__).resolve().parent
    manifest_check(folder)
    if not options.integrity_only:
        run(folder)


if __name__ == "__main__":
    main()
