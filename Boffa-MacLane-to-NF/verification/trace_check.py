"""Compare compiled module coverage and the actual Lake invocations with the release."""
import hashlib
import json
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run without python -O")
sources = sorted([*Path(".").glob("*.lean"), *Path("StrictHomogeneity").rglob("*.lean")])
assert len(sources) == 42
inventory = Path("verification/inventory.log").read_text()
safe = set(Path("verification/safe.txt").read_text().splitlines())
assert "INVENTORY_PASS with 1977 export roots" in inventory and len(safe) == 1977
for source in sources:
    name = ".".join(source.with_suffix("").parts)
    tr = Path(".lake/build/lib/lean") / source.with_suffix(".trace")
    messages = [x["message"] for x in json.loads(tr.read_text())["log"]]
    assert any("--trust=0" in m and "-Dbackward.isDefEq.respectTransparency=false" in m
               and str(source) in m for m in messages), source
    assert "Module " + name + " |" in inventory, name
    assert not re.search(r"\b(sorry|admit|native_decide|sorryAx)\b|^\s*axiom\s",source.read_text(),re.M), name
    print(hashlib.sha256(source.read_bytes()).hexdigest(), source)
print("Passed Lake invocation and module coverage checks on",len(sources),"modules.")
deps = {l.split("\t")[1] for l in inventory.splitlines() if l.startswith("DEPENDENCY\t")}
needed = ["Ground.completeness","Ground.soundness","Ground.termModel","Ground.TermQuotient.truth",
          "Tableau.saturate","Tableau.Refute","Ground.Bad","StrictHomogeneity.MacLane.boffa",
          "StrictHomogeneity.MacLane.modelTransfer","StrictHomogeneity.BoundedBoffa.NF_from_shift",
          "StrictHomogeneity.BoundedBoffa.BoffaOver_to_NF"]
for r in needed:
    assert r in deps, r
    print("Main theorem depends on", r)
for r in ["StrictHomogeneity.WeakBoffa.BoffaOver_to_NF", "StrictHomogeneity.WeakBoffa.NF_from_shift"]:
    assert r not in deps, r
    print("No dependency from the main theorem to", r)
for name in ("language", "axiom_fidelity", "schemes", "single_automorphism", "recursion", "dependencies", "syntactic"):
    thm = "BoffaAudit." + name
    assert thm in safe, name
    print("Audit theorem present", thm)
