"""Fresh replay of the two-column-uniform C7^5 result, including its witness.

The biggest risks are a stale or truncated catalogue, a mismatch between the
linear certificate and the search, symmetries or repeated points lost when
counting triples, unchecked crossings and dependence on floating point.
Rebuild in a fresh directory. Use --independent for a second catalogue,
or --short for the 343 construction and integral averaging inequality only.
Use a 64-bit C++17 compiler that provides signed __int128 and supports
__builtin_popcountll and __builtin_ctzll. All intermediate files are local.
"""

import argparse
import contextlib
import gzip
import hashlib
import importlib.util
import itertools
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HOME = Path(__file__).resolve().parent
DATA = ["powers.txt.gz", "eqterms.txt", "rate.txt", "LICENSE-catalog"]
SOURCES = ["catalog", "second_catalog", "prices", "hunt", "finish", "gramcheck"]
CHECKS = (
    DATA
    + [v + ".cpp" for v in SOURCES]
    + ["checkprice.py", "crossings.hpp", "motions.hpp", "replay.py"]
)
EXPECTED = [
    [11196294, 12267128, 12267128, 6],
    [1439842, 928672, 15787424, 6],
    [144133, 56590, 8658270, 0],
    [10768, 2646, 2563974, 0],
    [534, 96, 465120, 0],
    [15, 4, 81396, 0],
]


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def control():
    C = [
        (a, b, c, (a + b + 3 * c) % 7, (2 * a + 4 * b + c) % 7)
        for a, b, c in itertools.product(range(7), repeat=3)
    ]
    assert len(set(C)) == 343
    count = 0
    for x, y in itertools.combinations(C, 2):
        assert any(2 <= (a - b) % 7 <= 5 for a, b in zip(x, y, strict=True))
        count += 1
    assert count == 58653
    for i, j in itertools.combinations(range(5), 2):
        assert all(
            sum(x[i] == a and x[j] == b for x in C) == 7
            for a, b in itertools.product(range(7), repeat=2)
        )
    return {
        "words": len(C),
        "separated_pairs": count,
        "cell_count": 7,
        "sha256_flattened_bytes": hashlib.sha256(
            bytes(itertools.chain.from_iterable(C))
        ).hexdigest(),
    }


def replay(folder, short=False, independent=False):
    def command(args, stdin=None, stdout=None):
        print(" ".join(map(str, args)), file=sys.stderr, flush=True)
        with contextlib.ExitStack() as stack:
            source = (
                stack.enter_context((folder / stdin).open("rb"))
                if stdin
                else subprocess.DEVNULL
            )
            dest = (
                stack.enter_context((folder / stdout).open("wb"))
                if stdout
                else subprocess.DEVNULL
            )
            r = subprocess.run(
                args, cwd=folder, stdin=source, stdout=dest, stderr=subprocess.PIPE
            )
        if r.returncode:
            print(r.stderr.decode(errors="replace"), file=sys.stderr)
            raise RuntimeError((args, r.returncode))
        return r.stderr.decode()

    out = {"inputs": {p: digest(HOME / p) for p in CHECKS}, "lower": control()}
    for p in SOURCES:
        if (short and p != "gramcheck") or (p == "second_catalog" and not independent):
            continue
        args = [
            os.environ.get("CXX", "c++"),
            "-O3",
            "-std=c++17",
            "-UNDEBUG",
            str(HOME / (p + ".cpp")),
            "-o",
            p,
        ]
        command(args)
    with gzip.open(HOME / "powers.txt.gz", "rb") as g, (folder / "powers.txt").open(
        "wb"
    ) as w:
        shutil.copyfileobj(g, w)
    command(["./gramcheck"], "powers.txt", "gram.txt")
    spec = importlib.util.spec_from_file_location("price_check", HOME / "checkprice.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    with contextlib.redirect_stdout(sys.stderr):
        out["averaging"] = module.check_columns(
            folder / "gram.txt", HOME, folder / "weights.bin"
        )
    out["averaging"]["gram_sha256"] = digest(folder / "gram.txt")
    if short:
        return out
    out["catalogue"] = {}
    for n, count, labelled in [(33, 1016, 16672544), (32, 7266200, 119617597736)]:
        fname = f"c{n}.bin"
        command(["./catalog", str(n)], stdout=fname)
        assert (folder / fname).stat().st_size == count * 56
        entry = {
            "classes": count,
            "labelled": labelled,
            "sha256": digest(folder / fname),
        }
        if independent:
            command(["./second_catalog", str(n)], stdout="second.bin")
            command(["./second_catalog", str(n), fname], stdout="first.bin")
            entry["common_normal_form"] = digest(folder / "first.bin")
            assert entry["common_normal_form"] == digest(folder / "second.bin")
        out["catalogue"][str(n)] = entry
    command(["./prices"], stdout="ratesort.txt")
    out["prices_sha256"] = digest(folder / "ratesort.txt")
    lines = command(["./hunt"], stdout="slabs.txt")
    rows = re.findall(
        r"e=(\d+) eligible=(\d+) aligned=(\d+) splits=(\d+) pass=(\d+)", lines
    )
    assert [list(map(int, v)) for v in rows] == [
        [i, *a] for i, a in enumerate(EXPECTED)
    ]
    out["cases"] = {
        "by_extra": EXPECTED,
        "splits": sum(v[2] for v in EXPECTED),
        "slabs_sha256": digest(folder / "slabs.txt"),
    }
    command(["./finish"], "slabs.txt", "endpoints.txt")
    end = (folder / "endpoints.txt").read_text().splitlines()
    assert len(end) == 12
    report = [list(map(int, line.replace(" -> ", " ").split())) for line in end]
    assert all(len(r) == 9 and min(r[5:]) > 0 for r in report)
    out["cases"]["disjoint_reports"] = report
    out["cases"]["survivors"] = 0
    return out


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    ap = argparse.ArgumentParser(description=__doc__)
    opts = ap.add_mutually_exclusive_group()
    opts.add_argument("--independent", action="store_true")
    opts.add_argument("--short", action="store_true")
    args = ap.parse_args()
    with tempfile.TemporaryDirectory(prefix="oa7-") as tmp:
        print(
            json.dumps(
                replay(Path(tmp), args.short, args.independent),
                sort_keys=True,
                indent=2,
            )
        )
