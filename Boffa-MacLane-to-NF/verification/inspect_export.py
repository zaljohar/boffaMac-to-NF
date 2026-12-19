"""Cross-check Lean 4.36 exports, root coverage and allowed axioms."""
from pathlib import Path
from collections import Counter
import hashlib
import json
import sys

if not __debug__:
    raise RuntimeError("Run without python -O")

def lines(path):
    xs = Path(path).read_text().splitlines()
    assert xs and len(set(xs)) == len(xs)
    return xs

def inspect(path):
    names, decs = {0: ""}, {}
    expected = set(json.loads(Path("comparator.json").read_text())["theorem_names"])
    roots = set(lines("roots.txt"))
    safe = set(lines("safe.txt"))
    assert len(expected) == 17 and len(roots) == 58 and roots <= safe
    counts = Counter()
    def add(kind, decl):
        name = names[decl["name"]]
        assert name not in decs, (name, path)
        assert not decl.get("isUnsafe") and decl.get("safety", "safe") == "safe", name
        decs[name] = kind
        counts[kind] += 1
    sha = hashlib.sha256()
    with path.open("rb") as stream:
        for i, line in enumerate(stream):
            sha.update(line)
            obj = json.loads(line)
            if i == 0:
                assert obj["meta"]["lean"]["version"] == "4.36.0"
                print(json.dumps(obj))
            if "in" in obj:
                part = obj.get("str") or obj.get("num")
                base = names[part["pre"]]
                names[obj["in"]] = (base+"." if base else "")+str(part.get("str", part.get("i")))
            for k in ["thm", "axiom", "def", "opaque", "quot"]:
                if k in obj:
                    add(k, obj[k])
            if "inductive" in obj:
                for kind in ("types", "ctors", "recs"):
                    for c in obj["inductive"][kind]:
                        add(kind, c)
    print(path, sha.hexdigest())
    print("Total", len(decs), dict(counts))
    axioms = sorted(n for n,k in decs.items() if k == "axiom")
    print("Axioms", axioms)
    assert set(axioms) == {"Quot.sound", "propext", "Classical.choice"}
    assert "sorryAx" not in decs
    if path.stem in ("endpoints", "safe"):
        assert all(decs.get(r) == "thm" for r in roots)
        print("All", len(roots), "selected theorem roots are present.")
    else:
        assert all(decs.get(r) == "thm" for r in expected)
        print("All", len(expected), "comparison targets are present.")
    if path.stem == "safe":
        assert not (safe - decs.keys()), sorted(safe - decs.keys())[:5]
        print("All", len(safe), "safe project roots are present.")
        print("Project records", dict(Counter(decs[r] for r in safe)))
    print("PASS", path)

for arg in sys.argv[1:]:
    inspect(Path(arg))
