"""Rebuild the tensor proof package from source in a fresh directory.

Run in a Lean 4.33.1 mathlib environment. A replay must not pick up an old
local olean, miss a declaration or its axioms, accept a changed dependency,
leave a warning unnoticed, or merely trust recorded finite counts.
"""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

if not __debug__:
    raise SystemExit("Keep assertions enabled")

modules = {
    "TensorCuts": "tensor-cuts",
    "TensorFusion": "tensor-fusion",
    "TensorBias": "tensor-bias",
    "TensorBiasUpper": "tensor-bias-upper",
    "TensorBiasLower": "tensor-bias-lower",
    "TensorPartition": "tensor-partition",
    "TensorSpecialization": "tensor-specialization",
    "TensorFactors": "tensor-factors",
    "TensorBalanced": "tensor-balanced",
    "TensorReturns": "tensor-returns",
    "TensorInformation": "tensor-information",
    "TensorDecoder": "tensor-decoder",
    "TensorSampling": "tensor-sampling",
    "TensorAmplification": "tensor-amplification"
}
here = Path(__file__).resolve().parent
receipts = here.parent
if not (receipts / "tensor-cuts-verification.json").is_file():
    receipts = receipts / "systematic-submission"
flags = ["-DElab.async=false","-j1"]


def sha(data):
    return hashlib.sha256(data).hexdigest()


def rebuild(tmp):
    env = dict(os.environ)
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH","").split(os.pathsep) if p]
    env["LEAN_PATH"] = os.pathsep.join(map(str,[tmp,*paths]))
    lean = os.environ.get("LEAN","lean")
    version = subprocess.check_output([lean,"--version"],env=env,text=True)
    assert re.search(r"version 4\.33\.1\b",version),version
    checked = {}
    number = 0
    for name,slug in modules.items():
        record = json.loads((receipts / (slug+"-verification.json")).read_bytes())
        data = (here/(name+".lean")).read_bytes()
        src = data.decode()
        assert record["lean"]=="4.33.1" and record["flags"]==flags
        assert record["source"]==name+".lean" and record["source_sha256"]==sha(data)
        assert record["exit_code"] == 0
        for dep,digest in record["dependency_source_hashes"].items():
            assert checked[dep]==digest
        for dep in re.findall(r"^import (\w+)$",src,re.M):
            assert dep=="Mathlib" or dep in record["dependency_source_hashes"]
        assert not re.search(r"\b(sorry|admit|native_decide|axiom)\b",src)
        ns = re.search(r"^namespace (SevenCycle\.\w+)$",src,re.M)[1]
        names = [ns+"."+n for n in re.findall(r"^theorem (\w+)",src,re.M)]
        assert names and names==re.findall(r"^#print axioms ([\w.]+)$",src,re.M)
        (tmp/(name+".lean")).write_bytes(data)
        print("Checking",name,file=sys.stderr,flush=True)
        proc = subprocess.run([lean,*flags,"-o",name+".olean",name+".lean"],
                              cwd=tmp,env=env,text=True,capture_output=True)
        log = proc.stdout+proc.stderr
        if proc.returncode or "warning:" in log or "error:" in log:
            raise RuntimeError(log)
        actual = {}
        for line in log.splitlines():
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",line)
            if m:
                ax = [s.strip() for s in (m[2] or "").split(",") if s.strip()]
                assert set(ax)<={"propext","Classical.choice","Quot.sound"}
                actual[m[1]] = ax
        assert actual==record["axiom_audit"] and set(names)==set(actual)
        number += len(names)
        checked[name]=sha(data)
    return dict(lean="4.33.1",flags=flags,checked=number,sources=checked)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="tensor-check-") as td:
        result = rebuild(Path(td))
    result["replays"]={}
    for stem in ["tensor_cuts","tensor_fusion"]:
        data=subprocess.check_output([sys.executable,"-I",str(here/(stem+".py"))])
        assert data==(here/(stem.replace("_","-")+"-replay.json")).read_bytes()
        result["replays"][stem]=sha(data)
    print(json.dumps(result,indent=2,sort_keys=True))
