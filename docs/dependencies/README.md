# Boffa-MacLane to NF · Dependency graphs

## Proof of the main implication

![Four direct theorem inputs to the relative consistency theorem](proof.svg)

The [main proof](../../Boffa-MacLane-to-NF/Consistency.lean) applies completeness to the source theory using its countable signature. The model transfer then gives a model of NF. Soundness rules out a finite refutation of NF. The definition of `MacLane.boffa` specifies all the source axioms. The proof takes source consistency as a hypothesis.

Each arrow goes from a prerequisite to a declaration that directly references it. The upper boxes show selected supporting theorems. The four colored boxes show **all four direct theorem references** of `conNF_of_conBoffaMacLane`. Its type and proof also reference five definitions. The diagram abbreviates names by omitting the `StrictHomogeneity.` prefix.

## Explore individual declarations

Download [explorer.html](explorer.html) with GitHub’s **Download raw file** button and open it in a browser. The graph works offline. Links to Lean source files open GitHub.

- Choose one of the 17 frozen statements or seven audit theorems, or search for a declaration or module.
- Select a prerequisite on the left or a declaration that uses the result on the right. On narrow screens both lists appear below the selection.
- Follow `MacLane.modelTransfer` to `BoundedBoffa.BoffaOver_to_NF`, then to `BoundedBoffa.from_boffa_over` and `BoundedBoffa.NF_from_shift` to see where bounded Separation enters the construction.
- Select `BoffaAudit.axiom_fidelity` to see where least-rank existence and the interpretation of the comparison formula are checked. The source theory includes the Rank sentence. The proof of least-rank existence belongs to this separate audit.

The explorer includes 1,977 safe project declarations and 11,558 distinct direct references. References include types, proof terms, definition bodies, inductive declarations, constructors and recursor rules. The graph excludes self-loops, compiler-only names, unsafe and partial declarations, and external libraries. Inductive declarations can form cycles.

The main result has 499 other project dependencies. Including the result itself gives the same 500 declarations, of which 238 are theorems, as the [Lean inventory](../../Boffa-MacLane-to-NF/verification/inventory.log).

## Module imports

![All 42 modules with the 45 direct imports between them](modules.svg)

An arrow from A to B means that B imports A. Read the top five rows in alternating directions, starting at `Syntax`. The final `StrictHomogeneity` module imports the whole chain. The lower section shows the finite tableau calculus, the specialization to the source theory and the audit modules.

A module contributes to the main theorem when at least one declaration from it is reachable from the theorem’s type or proof. For example, `WeakBoffa` supplies the NF theory. The proof uses the bounded construction in `BoundedBoffa`, and does not use the full-Separation theorem `WeakBoffa.BoffaOver_to_NF`.

## Reproduce the diagrams

From the repository root, with the [pinned Lean 4.36 toolchain and dependencies](../../Boffa-MacLane-to-NF/README.md#reproduction) installed, run the following commands. The Python generator uses only the standard library and requires Python 3.9 or newer.

```sh
(
  cd Boffa-MacLane-to-NF
  lake build
  lake env lean --trust=0 ../docs/dependencies/Extract.lean > ../docs/dependencies/nodes.tsv
)
python3 docs/dependencies/generate.py docs/dependencies/nodes.tsv
```

The extractor uses the same reference rules as [Inventory.lean](../../Boffa-MacLane-to-NF/verification/Inventory.lean). The generator checks all names against `safe.txt`, checks the main dependency set against the inventory, verifies the selected proof edges and reads imports from the Lean sources. It regenerates both SVGs and replaces the embedded graph data in `explorer.html`. The intermediate `nodes.tsv` is only needed during generation.
