"""Generate the two GitHub diagrams and offline Lean dependency explorer."""
from collections import Counter
from html import escape
from pathlib import Path
import json
import re
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[1] / "Boffa-MacLane-to-NF"
VER = SRC / "verification"
SH = "StrictHomogeneity"
ML = SH + ".MacLane."
BB = SH + ".BoundedBoffa."
MAIN = ML + "conNF_of_conBoffaMacLane"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read_nodes(path):
    nodes = {}
    for line in path.read_text().splitlines():
        if line.startswith("NODE\t"):
            _, name, module, kind, *deps = line.split("\t")
            require(name not in nodes and name not in deps, name)
            nodes[name] = (module, kind, sorted(set(deps)))
    require(set(nodes) == set((VER / "safe.txt").read_text().splitlines()), "Unexpected project names")
    todo, used = [MAIN], set()
    while todo:
        name = todo.pop()
        if name not in used:
            used.add(name)
            todo.extend(nodes[name][2])
    inventory = (VER / "inventory.log").read_text()
    expected = set(re.findall(r"^DEPENDENCY\t(.+)$", inventory, re.M))
    require(used == expected, "Main theorem dependencies differ from the Lean inventory")
    return nodes, used


def read_imports():
    paths = [*SRC.glob("*.lean"), *(SRC / SH).glob("*.lean")]
    modules = {p.relative_to(SRC).with_suffix("").as_posix().replace("/", "."): p for p in paths}
    require(len(modules) == 42, "Update the module layout for this release")
    imports = {}
    for name, p in sorted(modules.items()):
        names = re.findall(r"^(?:public )?import\s+(\S+)", p.read_text(), re.M)
        imports[name] = [n for n in names if n in modules]
        require(all(n in modules or n.startswith("Mathlib.") for n in names), str(p))
    return imports


class Diagram:
    def __init__(self, width, height, title, description):
        self.lines = [f'<svg xmlns="http://www.w3.org/2000/svg" width="{width}" height="{height}" '
                      f'viewBox="0 0 {width} {height}" role="img" aria-labelledby="title desc">',
                      f'<title id="title">{escape(title)}</title><desc id="desc">{escape(description)}</desc>',
                      '<defs><marker id="end" viewBox="0 0 10 10" refX="9" refY="5" '
                      'markerWidth="6" markerHeight="6" orient="auto-start-reverse">'
                      '<path d="M0 0 L10 5 L0 10 Z" fill="#526e80"/></marker></defs>']
        self.box(0, 0, width, height, "#f7f9fb", radius=14)

    def box(self, x, y, w, h, fill, stroke="none", radius=10):
        self.lines.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{radius}" '
                          f'fill="{fill}" stroke="{stroke}" stroke-width="1.4"/>')

    def label(self, x, y, text, size=17, color="#14344b", weight=400, anchor="middle", mono=False):
        face = "Consolas, Liberation Mono, monospace" if mono else "Arial, Liberation Sans, sans-serif"
        self.lines.append(f'<text x="{x}" y="{y}" font-family="{face}" font-size="{size}" '
                          f'font-weight="{weight}" text-anchor="{anchor}" fill="{color}">{escape(text)}</text>')

    def arrow(self, d):
        self.lines.append(f'<path d="{d}" fill="none" stroke="#526e80" stroke-width="2" '
                          'stroke-linejoin="round" marker-end="url(#end)"/>')

    def finish(self, name):
        (HERE / name).write_text("\n".join(self.lines + ["</svg>", ""]))


def proof_graph(nodes):
    # Each upper box lists actual direct theorem references of its lower box.
    cols = [
        ("Source language", "Membership and shift", ["The two nonlogical symbols", "form a countable signature."],
         [ML + "source_symbols"], ML + "source_countable", "Countable signature"),
        ("Completeness", "Term model", ["A saturated branch yields", "a countable model."],
         ["Ground.countable_model"], "Ground.completeness", "Source model"),
        ("Model transfer", "Bounded Separation", ["The Scott shift supplies", "a coded bijection."],
         [ML + "core", BB + "BoffaOver_to_NF"], ML + "modelTransfer", "Model of NF"),
        ("Soundness", "Tableau rules", ["A model rules out a finite", "refutation of its theory."],
         ["Tableau.sound", "Ground.laws", "Ground.witness", "Ground.locality"], "Ground.soundness", "No refutation"),
    ]
    require({n for n in nodes[MAIN][2] if nodes[n][1] == "thm"} == {c[4] for c in cols},
            "The theorem inputs have changed")
    g = Diagram(1120, 570, "Boffa-MacLane to NF · Proof dependencies",
                "Four direct theorem inputs to the relative consistency proof, with selected supporting results.")
    g.label(28, 43, "Proof dependencies", 28, weight=700, anchor="start")
    g.label(1092, 41, "Boffa-MacLane to NF   /   Lean 4.36", 17, "#486376", anchor="end")
    g.label(28, 74, "Selected prerequisites point to the theorems that use them.", 19, "#435e71", anchor="start")
    for i, (category, title, explanation, parents, name, result) in enumerate(cols):
        require(set(parents) <= set(nodes[name][2]), f"Missing edge to {name}")
        x = 155 + i * 270
        # The two logic results share a color. The source and transfer stay distinct.
        ink, pale = [("#5b458a", "#ede9fa"), ("#1c537e", "#e0eefb"),
                     ("#006456", "#d6f3ec"), ("#1c537e", "#e0eefb")][i]
        g.label(x, 115, category.upper(), 15, ink, 700)
        g.box(x-126, 132, 252, 188, "#ffffff", "#c5d3dd")
        g.label(x, 163, title, 20, weight=700)
        for j, line in enumerate(explanation):
            g.label(x, 190 + j*21, line, 17, "#375469")
        for j, p in enumerate(parents):
            short = p.removeprefix(SH + ".")
            g.label(x, 277 + (2*j-len(parents)+1)*10, short, 13.5 if len(short) > 26 else 14.6, ink, mono=True)
        g.arrow(f"M{x} 320 V352")
        g.box(x-126, 354, 252, 78, pale)
        g.label(x, 384, result, 20, ink, 700)
        g.label(x, 412, name.removeprefix(SH + "."), 15, ink, mono=True)
        end_x = [335, 475, 645, 785][i]
        g.arrow(f"M{x} 432 C{x} 460 {end_x} 444 {end_x} 474")
    g.box(230, 476, 660, 76, "#103d52")
    g.label(560, 508, "Con(B)  →  Con(NF)", 28, "#ffffff", 700)
    g.label(560, 535, MAIN, 17, "#ddf2f6", mono=True)
    g.finish("proof.svg")


def module_graph(imports, nodes, used):
    # Fold the long StrictHomogeneity import chain across five rows.
    chain = [SH]
    while imports[chain[-1]]:
        parent, = imports[chain[-1]]
        require(parent not in chain, "Cyclic imports")
        chain.append(parent)
    chain.reverse()
    require(len(chain) == 30, "Check the StrictHomogeneity layout")
    counts = Counter(nodes[n][0] for n in used)
    g = Diagram(1500, 1150, "Boffa-MacLane to NF · Lean module imports",
                "All direct imports inside the 42-module project. The arrows point to the importing module.")
    g.label(36, 51, "Lean module imports", 33, weight=700, anchor="start")
    g.label(1464, 49, f"{len(imports)} modules   /   {sum(map(len, imports.values()))} direct imports", 20,
            "#456478", anchor="end")
    g.label(36, 86, "Arrows point to the importing module. External libraries are omitted.", 21, "#415e72", anchor="start")
    g.box(36, 109, 24, 22, "#d6f3ec", "#53a797", 5)
    g.label(72, 127, "Supplies a declaration used by the main result", 19, "#075c51", anchor="start")
    g.box(610, 109, 24, 22, "#ffffff", "#a9bece", 5)
    g.label(646, 127, "Other project modules", 19, "#415e72", anchor="start")
    g.box(1005, 109, 24, 22, "#103d52", radius=5)
    g.label(1041, 127, "Defines the main theorem", 19, "#103d52", anchor="start")
    g.label(36, 177, "SET THEORY    /    StrictHomogeneity.*", 17, "#426177", 700, "start")
    points = {}
    for i, name in enumerate(chain):
        row, col = divmod(i, 6)
        points[name] = (150 + (5-col if row % 2 else col) * 240, 224 + 92*row)
    points.update({
        "Tableau": (150, 729), "Ground": (600, 729),
        "Clauses": (150, 826), "Realization": (425, 826), "TermModel": (700, 826),
        "MacLane": (1050, 729), "TransferTests": (1350, 729), "RankExistence": (1350, 925),
        "Completeness": (425, 925), "Consistency": (800, 925), "Audits": (1050, 1020),
        "BoffaMacLane": (1050, 1105),
    })
    require(set(points) == set(imports), "Missing module")
    g.label(36, 683, "FINITE TABLEAUX", 17, "#426177", 700, "start")
    g.label(744, 683, "SPECIALIZATION AND AUDITS", 17, "#426177", 700, "start")
    for name, parents in imports.items():
        x, y = points[name]
        for parent in parents:
            px, py = points[parent]
            if y == py:
                d = 1 if x > px else -1
                g.arrow(f"M{px+104*d} {py} H{x-106*d}")
            elif x == px:
                g.arrow(f"M{x} {py+26} V{y-28}")
            else:
                # Each landing point identifies one import, including at joins.
                bend, offset = {
                    ("Ground", "Clauses"): (768, 56), ("Ground", "TermModel"): (775, 0),
                    ("Ground", "Realization"): (781, 0),
                    ("Clauses", "Completeness"): (875, -64), ("TermModel", "Completeness"): (875, 64),
                    (SH, "MacLane"): (634, 0), ("MacLane", "RankExistence"): (855, -65),
                    ("MacLane", "Consistency"): (865, 0),
                    ("Consistency", "Audits"): (966, -64), ("RankExistence", "Audits"): (966, 64),
                    ("TransferTests", "Audits"): (980, 90),
                }[parent, name]
                if parent == "TransferTests":
                    g.arrow(f"M{px+104} {py} H1480 V1020 H1156")
                else:
                    start = px + {("Ground", "Clauses"): -64, ("Ground", "TermModel"): 64,
                                  ("MacLane", "RankExistence"): 52, ("MacLane", "Consistency"): -52}.get((parent, name), 0)
                    g.arrow(f"M{start} {py+26} V{bend} H{x+offset} V{y-28}")
    for name, (x, y) in points.items():
        bg, stroke, text = ("#d6f3ec", "#53a797", "#075c51") if name in counts else ("#ffffff", "#a9bece", "#415e72")
        if name == "Consistency":
            bg, stroke, text = "#103d52", "#103d52", "#ffffff"
        g.box(x-104, y-26, 208, 52, bg, stroke, 8)
        g.label(x, y+6, name.removeprefix(SH + "."), 18, text, 700)
    g.label(36, 1061, "Boffa-MacLane to NF", 26, weight=700, anchor="start")
    g.label(36, 1094, "A module can import code that the final proof never uses.", 19, "#415e72", anchor="start")
    g.label(36, 1120, f"The proof and its type use declarations from {len(counts)} modules, including Consistency.", 19, "#415e72", anchor="start")
    g.finish("modules.svg")


def explorer(nodes, used):
    names = sorted(nodes)
    ids = {name: i for i, name in enumerate(names)}
    frozen = re.findall(r"\(`(Frozen[.]\w+), ``([.\w]+)\)", (VER / "Solution.lean").read_text())
    require([key for key, _ in frozen] == json.loads((VER / "comparator.json").read_text())["theorem_names"],
            "Solution and comparator disagree")
    audits = [n for n in (VER / "roots.txt").read_text().splitlines() if n.startswith("BoffaAudit.")]
    require(len(frozen) == 17 and len(audits) == 7, "Check frozen and audit names")
    rows = [[n, m, k, [ids[d] for d in deps]] for n in names for m, k, deps in [nodes[n]]]
    data = dict(rows=rows, main=ids[MAIN], proof=sorted(ids[n] for n in used),
                frozen=[[key, ids[value]] for key, value in frozen], audits=[ids[n] for n in audits])
    page = HERE / "explorer.html"
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":")).replace("<", r"\u003c")
    # Keep individual records on short lines for readable changes in Git.
    raw = raw.replace('],["', '],\n["')
    template = page.read_text()
    begin = '<script id="graph" type="application/json">'
    prefix, rest = template.split(begin)
    _, suffix = rest.split("</script>", 1)
    page.write_text(prefix + begin + raw + "</script>" + suffix)


if __name__ == "__main__":
    nodes, used = read_nodes(Path(sys.argv[1]))
    imports = read_imports()
    proof_graph(nodes)
    module_graph(imports, nodes, used)
    explorer(nodes, used)
    print(len(nodes), "declarations,", sum(len(row[2]) for row in nodes.values()), "references,", len(used), "in the main closure")
