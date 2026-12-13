"""Rebuild the Lean results and cross-check both integer certificates.

The main risks are stale dependencies, loss of a sign or an ordering in
a triple, a changed search, and confusing the scope of the two checks.
--redo regenerates the complete catalogue in two ways and reruns the
search. The default checks the short arithmetic and the search receipt.
"""

from importlib.util import module_from_spec, spec_from_file_location
import hashlib
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
FOLDER = HERE / "uniform"
MODULES = {
    "UniformFive": "uniform-five",
    "UniformBands": "uniform-bands",
    "UniformLocal": "uniform-local",
    "UniformEnergy": "uniform-energy",
    "UniformTags": "uniform-tags",
    "UniformMasks": "uniform-masks",
    "UniformRates": "uniform-rates",
}


def load(name, path):
    spec = spec_from_file_location(name, path)
    mod = module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def lean():
    audit = load("tensor_verify", HERE / "tensor_verify.py")
    audit.modules = MODULES
    with tempfile.TemporaryDirectory(prefix="c7-uniform-lean-") as path:
        result = audit.rebuild(Path(path))
    assert result["checked"] == 76
    return result


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def alternative():
    with tempfile.TemporaryDirectory(prefix="second-oa7-") as td:
        wd = Path(td)
        subprocess.run(
            [
                os.environ.get("CXX", "c++"),
                "-std=c++17",
                "-O3",
                "-UNDEBUG",
                str(FOLDER / "othergram.cpp"),
                "-o",
                "othergram",
            ],
            cwd=wd,
            check=True,
        )
        with (wd / "gram").open("wb") as dest:
            subprocess.run(
                ["./othergram"],
                cwd=wd,
                check=True,
                input=gzip.decompress((FOLDER / "powers.txt.gz").read_bytes()),
                stdout=dest,
            )
        result = subprocess.check_output(
            [sys.executable, "-I", str(FOLDER / "otherprice.py"), str(FOLDER), "gram"],
            cwd=wd,
        )
        return json.loads(result)


def check_search(redo=False):
    raw = (FOLDER / "replay.json").read_bytes()
    data = json.loads(raw)
    replay = load("replay", FOLDER / "replay.py")
    assert set(replay.CHECKS) == set(data["inputs"])
    for f, v in data["inputs"].items():
        assert sha(FOLDER / f) == v
    current = subprocess.check_output(
        [
            sys.executable,
            "-I",
            str(FOLDER / "replay.py"),
            "--independent" if redo else "--short",
        ]
    )
    if redo:
        assert current == raw
    else:
        assert json.loads(current) == {
            k: data[k] for k in ("inputs", "averaging", "lower")
        }
    assert data["lower"] == replay.control()
    for size, classes, labelled in [(32, 7266200, 119617597736), (33, 1016, 16672544)]:
        d = data["catalogue"][str(size)]
        assert (d["classes"], d["labelled"]) == (classes, labelled)
        assert len(d["common_normal_form"]) == 64
    assert data["catalogue"]["32"]["common_normal_form"] == (
        "ac81fc4a6416a0f4dafdc47d902ae84a1cda753f1133f932dc6ce623d766911c"
    )
    assert data["cases"]["by_extra"] == replay.EXPECTED
    assert data["cases"]["splits"] == sum(r[2] for r in replay.EXPECTED) == 39823312
    assert (
        len(data["cases"]["disjoint_reports"])
        == sum(r[3] for r in replay.EXPECTED)
        == 12
    )
    assert data["cases"]["survivors"] == 0
    tagged = subprocess.check_output(
        [sys.executable, "-I", str(HERE / "uniform_tags.py")]
    )
    assert tagged == (HERE / "uniform-tags.json").read_bytes()
    assert json.loads(tagged)["projective"]["words"] == 125881
    alt = alternative()
    assert data["averaging"] == alt and alt["margin"] > 0
    assert 20 * alt["upper_numerator"] < 33 * alt["denominator"]
    return {
        "search_receipt": hashlib.sha256(raw).hexdigest(),
        "independent_arithmetic": alt,
        "additional_inputs": {
            str(name.relative_to(HERE)): sha(name)
            for name in [
                HERE / "tensor_verify.py",
                HERE / "uniform_tags.py",
                HERE / "uniform-tags.json",
                HERE / "pair-five.txt",
                HERE / "uniform_verify.py",
                FOLDER / "othergram.cpp",
                FOLDER / "otherprice.py",
            ]
        },
    }


def main():
    if not __debug__ or sys.argv[1:] not in ([], ["--redo"]):
        raise SystemExit("Use python3 -I uniform_verify.py [--redo] with assertions")
    result = check_search(len(sys.argv) > 1)
    result["lean"] = lean()
    print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
