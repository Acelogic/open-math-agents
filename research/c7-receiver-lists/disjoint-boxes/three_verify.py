"""Rebuild the proof of the real three-point obstruction and exact matrix example.

Risks include changing a tested constraint, missing a symmetry or zero
after merging copies, or using the analytic extension as if it were a
Lean theorem. Only declarations rebuilt in the first stage count as Lean.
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
    "ThreeSpace": "three-space",
    "ThreeLinear": "three-linear",
    "ThreeEstimates": "three-estimates",
    "ThreeWeights": "three-weights",
    "ThreeQuad": "three-quad",
    "ThreeScale": "three-scale",
    "ThreeForm": "three-form",
    "ThreeMatrix": "three-matrix",
    "ThreeCounts": "three-counts",
    "ThreePositive": "three-positive",
    "ThreeKernel": "three-kernel",
    "ThreePull": "three-pull",
    "ThreeContract": "three-contract",
    "ThreeTest": "three-test",
    "ThreeWhole": "three-whole",
    "ThreeOrbit": "three-orbit",
    "ThreeBalanced": "three-balanced",
    "ThreeMoment": "three-moment",
    "ThreeSmall": "three-small",
    "ThreeBlock": "three-block",
    "ThreeFibers": "three-fibers",
    "ThreeCompress": "three-compress",
    "ThreeDistinct": "three-distinct",
    "ThreeCofinal": "three-cofinal",
    "ThreeDistribution": "three-distribution",
    "ThreeCodes": "three-codes",
    "ThreeCollision": "three-collision",
    "ThreeLoss": "three-loss",
    "ThreeReject": "three-reject",
}


def main():
    if not __debug__ or sys.argv[1:] not in ([], ["--lean"]):
        raise SystemExit("Use python3 -I three_verify.py [--lean] with assertions")
    spec = spec_from_file_location("tensor_verify", HERE / "tensor_verify.py")
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    audit.modules = MODULES
    with tempfile.TemporaryDirectory(prefix="c7-three-lean-") as td:
        result = audit.rebuild(Path(td))
    assert result["checked"] == 366
    out = {"lean": result}
    if len(sys.argv) == 1:
        check = subprocess.check_output(
            [sys.executable, "-I", str(HERE / "three_example.py")]
        )
        assert check == (HERE / "three-example.json").read_bytes()
        tilt = subprocess.check_output(
            [sys.executable, "-I", str(HERE / "three_tilt.py")]
        )
        assert tilt == (HERE / "three-tilt.json").read_bytes()
        out["inputs"] = {
            f: audit.sha((HERE / f).read_bytes())
            for f in [
                "tensor_verify.py",
                "three_verify.py",
                "three_example.py",
                "three-example.json",
                "three_tilt.py",
                "three-tilt.json",
                "flat_bounds.py",
            ]
        }
    print(json.dumps(out, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
