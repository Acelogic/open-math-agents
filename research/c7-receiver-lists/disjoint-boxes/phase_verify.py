"""Clean Lean build and exact replay for the seven-cycle phase and grid proofs.

Failure modes include stale or unverified dependencies, omitted checked
declarations, incorrect walk classifications, wrong output boxes,
changed matrices and rounding in the exponential estimates. The tensor verifier already checks sources and axioms.
Use a Lean 4.33.1 mathlib environment and Python 3.10+ with assertions.
"""

from importlib.util import module_from_spec, spec_from_file_location
import json
from pathlib import Path
import subprocess
import sys
import tempfile


MODULES = {
    "TensorLayers": "tensor-layers",
    "TensorPhase": "tensor-phase",
    "TensorPhaseProduct": "tensor-phase-product",
    "PhaseOrbit": "phase-orbit",
    "PhaseElimination": "phase-elimination",
    "PhaseDensity": "phase-density",
    "PhaseCore": "phase-core",
    "PhaseBranch": "phase-branch",
    "PhaseGrid": "phase-grid",
    "PhaseOutputs": "phase-outputs",
    "PhaseMatching": "phase-matching",
    "PhaseRegions": "phase-regions",
    "PhaseBudget": "phase-budget",
    "PhaseSystematic": "phase-systematic",
}


def main():
    if not __debug__:
        raise RuntimeError("Run without -O")
    here = Path(__file__).resolve().parent
    spec = spec_from_file_location("tensor_verify", here / "tensor_verify.py")
    audit = module_from_spec(spec)
    spec.loader.exec_module(audit)
    audit.modules = MODULES
    with tempfile.TemporaryDirectory(prefix="c7-phase-") as path:
        result = audit.rebuild(Path(path))
    data = subprocess.check_output([sys.executable, "-I", str(here / "phase_walks.py")])
    assert data == (here / "phase-walks.json").read_bytes()
    result["inputs"] = {
        name: audit.sha((here / name).read_bytes())
        for name in (
            "pair-five.txt",
            "phase_walks.py",
            "phase-walks.json",
            "tensor_verify.py",
            "phase_verify.py",
        )
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
