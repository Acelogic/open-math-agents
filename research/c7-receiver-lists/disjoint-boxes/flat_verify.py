"""Rebuild the flat pair theorems with the original Lean and mathlib.

Risks are stale oleans, an unsupported axiom or declaration, accepting
ideal arithmetic as proof of a finite search, or moving a comparison
across a threshold by rounding. A separate exact arithmetic check
covers the estimates accompanying the analytic arguments.
"""

from importlib.util import module_from_spec, spec_from_file_location
from pathlib import Path
import json
import sys
import tempfile
import subprocess

HERE = Path(__file__).resolve().parent
MODULES = {
    "PairSeed": "pair-seed",
    "PairKernel": "pair-kernel",
    "PairBox": "pair-box",
    "PairEstimate": "pair-estimate",
    "PairMixture": "pair-mixture",
    "PairRelaxation": "pair-relaxation",
    "PairBalanced": "pair-balanced",
    "PairTheta": "pair-theta",
    "FlatPair": "flat-pair",
    "FlatProduct": "flat-product",
    "FlatPadding": "flat-padding",
    "FlatLift": "flat-lift",
    "FlatMarginal": "flat-marginal",
    "FlatBounds": "flat-bounds",
    "FlatWitness": "flat-witness",
    "FlatMaximum": "flat-maximum",
    "FlatCover": "flat-cover",
    "FlatDual": "flat-dual",
    "FlatCross": "flat-cross",
    "FlatActual": "flat-actual",
    "FlatReserve": "flat-reserve",
    "FlatPin": "flat-pin",
    "FlatSolve": "flat-solve",
    "FlatPay": "flat-pay",
    "FlatAdjust": "flat-adjust",
    "FlatSparse": "flat-sparse",
    "FlatDistance": "flat-distance",
}


def main():
    if not __debug__ or sys.argv[1:] not in ([], ["--lean"]):
        raise SystemExit("Use python3 -I flat_verify.py [--lean] with assertions")
    spec = spec_from_file_location("tensor_verify", HERE / "tensor_verify.py")
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    audit.modules = MODULES
    with tempfile.TemporaryDirectory(prefix="c7-flat-lean-") as td:
        result = audit.rebuild(Path(td))
    assert result["checked"] == 246
    out = {"lean": result}
    if len(sys.argv) == 1:
        check = subprocess.check_output(
            [sys.executable, "-I", str(HERE / "flat_bounds.py")]
        )
        assert check == (HERE / "flat-bounds.json").read_bytes()
        out["inputs"] = {
            f: audit.sha((HERE / f).read_bytes())
            for f in [
                "tensor_verify.py",
                "flat_verify.py",
                "flat_bounds.py",
                "flat-bounds.json",
                "uniform_tags.py",
                "pair-five.txt",
            ]
        }
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
