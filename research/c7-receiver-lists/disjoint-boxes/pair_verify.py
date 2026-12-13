"""Clean Lean build and exact replay for the seven-cycle pair problem.

Failure modes include stale or unverified dependencies, omitted checked
declarations, changed seeds, untested projection depths and rounding of
zero eigenvalues. The tensor verifier already checks sources and axioms.
Use a Lean 4.33.1 mathlib environment and Python 3.10+ with assertions.
"""
from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import subprocess
import sys
import tempfile


MODULES = {
    "PairSeed": "pair-seed",
    "PairKernel": "pair-kernel",
    "PairBox": "pair-box",
    "PairEstimate": "pair-estimate",
    "PairMixture": "pair-mixture",
    "PairRelaxation": "pair-relaxation",
    "PairBalanced": "pair-balanced",
    "PairTheta": "pair-theta",
    "PairProjection": "pair-projection",
    "PairActual": "pair-actual",
    "TensorCuts": "tensor-cuts",
    "TensorInformation": "tensor-information",
    "TensorDecoder": "tensor-decoder",
    "TensorSampling": "tensor-sampling",
    "PairEnergy": "pair-energy",
    "PairPure": "pair-pure",
    "PairSlices": "pair-slices"
}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    here = Path(__file__).resolve().parent
    spec = spec_from_file_location("tensor_verify",here/"tensor_verify.py")
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    audit.modules = MODULES
    with tempfile.TemporaryDirectory(prefix="c7-pairs-") as path:
        result = audit.rebuild(Path(path))
    data = subprocess.check_output([sys.executable,"-I",str(here/"pair_certificates.py")])
    assert data == (here/"pair-certificates.json").read_bytes()
    result["inputs"] = {name:audit.sha((here/name).read_bytes()) for name in
                        ("pair-seeds.json","pair-five.txt","pair_certificates.py",
                         "pair-certificates.json","tensor_verify.py","pair_verify.py")}
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__=="__main__":
    main()
