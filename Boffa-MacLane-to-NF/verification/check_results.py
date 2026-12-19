"""Check saved verification evidence, including both required negative controls."""
from pathlib import Path
import hashlib
import json
import re
if not __debug__:
    raise RuntimeError("Run without python -O")

def log(name, code=0):
    s = Path(name + ".log").read_text()
    assert s.rstrip().endswith("exit " + str(code)), name
    return s

for name in ["endpoints-paranoid", "safe-paranoid", "challenge-paranoid", "comparison"]:
    s = log(name)
    for kernel in ["Lean paranoid", "lean4lean", "nanoda", "con-leche", "con-ron", "Lean default"]:
        assert kernel + " kernel accepts the solution" in s, (kernel, name)
    for kernel in ["con-leche", "con-ron"]:
        assert re.search(kernel + r": accepted [0-9]+ declarations \(--verified\)", s)
    print("All six kernel runs accepted", name)
assert "Your solution is okay!" in log("comparison")
assert "theorem statement do not match: 'Frozen.concrete'" in log("negative", 1)
assert "unpermitted axiom" in log("forbidden", 1)
for name, cfg in [("endpoints","strict.json"),("safe","strict-safe.json")]:
    assert "+ nanoda_bin " + cfg in log(name + "-strict")
    c = json.loads(Path(cfg).read_text())
    assert c["export_file_path"] == name + ".ndjson" and c["unpermitted_axiom_hard_error"]
    assert set(c["permitted_axioms"]) == {"propext","Quot.sound","Classical.choice"}
print("Strict NanoDa accepted both exports and rejected the empty allowlist.")
print("The 17 statement comparisons passed and the changed main theorem was rejected.")
for stem,files in [("inspect",["safe","endpoints"]),("comparison-inspect",["Challenge","Solution","Control"])]:
    data=Path(stem+".log").read_text()
    for name in files:
        p = Path(name + ".ndjson")
        assert "PASS " + str(p) in data
        assert hashlib.sha256(p.read_bytes()).hexdigest() in data
print("All five export digests match the inspected files.")
assert "Build completed successfully" in Path("build.log").read_text()
assert "INVENTORY_PASS with 1977 export roots" in Path("inventory.log").read_text()
trace=Path("traces.log").read_text()
assert "Passed Lake invocation and module coverage checks on 42 modules." in trace
assert trace.count("Audit theorem present BoffaAudit.") == 7
for sha, src in re.findall(r"^([0-9a-f]{64}) (.+\.lean)$",trace,flags=re.M):
    assert hashlib.sha256((Path("..")/src).read_bytes()).hexdigest() == sha
print("The 42-module build, inventory, source digests and seven audit theorems were checked.")
