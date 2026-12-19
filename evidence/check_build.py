"""Check Lake traces and pre-existing archive digests from a new build.
Run from the project root with python3 /path/to/check_build.py
"""
import hashlib, json, pathlib, re, subprocess
P=pathlib.Path
if not __debug__: raise RuntimeError("Run with assertions enabled")
manifest = dict(row.split("  ",1)[::-1] for row in P("SHA256SUMS").read_text().splitlines())
srcs = sorted([*P().glob("*.lean"), *P("StrictHomogeneity").glob("*.lean")])
assert len(srcs)==42
build = P("verification/build.log").read_text()
built = re.findall(r"\] Built ([\w.]+) \(",build)
assert len(built)==len(srcs)==len(set(built))
assert "Build completed successfully" in build and "declaration uses 'sorry'" not in build
packages = json.loads(P("lake-manifest.json").read_text())["packages"]
project=(P(".lake/build/lib/lean")).resolve()
libraries={project}
for dep in packages:
    p=P(".lake/packages")/dep["name"]
    assert subprocess.check_output(["git","-C",p,"rev-parse","HEAD"],text=True).strip()==dep["rev"]
    assert not subprocess.check_output(["git","-C",p,"status","--porcelain","--untracked-files=no"],text=True).strip()
    libraries.add((p/".lake/build/lib/lean").resolve())
    print("Pinned revision and clean tracked files",dep["name"],dep["rev"])
for src in srcs:
    assert hashlib.sha256(src.read_bytes()).hexdigest()==manifest[str(src)]
    name=".".join(src.with_suffix("").parts)
    assert name in built
    tr=json.loads((project/src.with_suffix(".trace")).read_text())
    cmds=[e["message"] for e in tr["log"] if e["level"]=="trace" and "bin/lean " in e["message"]]
    assert len(cmds)==1
    cmd=cmds[0]
    paths={P(p).resolve() for p in re.search(r'LEAN_PATH=(\S+)',cmd).group(1).split(":")}
    assert paths==libraries,(name,paths-libraries,libraries-paths)
    assert f' {src.resolve()} -o {project/src.with_suffix(".olean")} ' in cmd
    assert "--trust=0 " in cmd
    print("Built from ZIP source with trust zero",name)
print("PASS 42 distinct project modules freshly built from unchanged ZIP sources.")
print("Only the new build and nine pinned dependency library directories occur on the project search paths.")
