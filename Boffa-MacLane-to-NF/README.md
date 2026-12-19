# Boffa-MacLane to NF

**Lean 4.36.0 · Mathlib v4.36.0 · five verification locks and seven audits passed**

The main result is a conditional consistency theorem for Quine’s New Foundations. In the source theory, take Mac Lane set theory without Choice, add Rank, then add the Boffa automorphism and Scott-cardinal shift axioms. If this theory has no finite first-order tableau refutation, then NF has no such refutation.

```lean
import BoffaMacLane
open StrictHomogeneity
#check MacLane.conNF_of_conBoffaMacLane
-- Ground.Consistent MacLane.boffa → Ground.Consistent WeakBoffa.NFTheory
#check MacLane.no_refutation_transfer
#check MacLane.finite_contradiction_transfer
#print axioms MacLane.conNF_of_conBoffaMacLane
```

The source consistency hypothesis remains open. This result gives no derivation of the Boffa extension from Mac Lane alone and no reverse implication.

## Proof guide

- [MacLane.lean](MacLane.lean) specifies the pure axioms, the rank formula and the three additional Boffa sentences. The theorem `boffa_iff` characterizes their joint satisfiability in one structure.
- [RankExistence.lean](RankExistence.lean) proves compatibility of internal hierarchies and existence and uniqueness of least stages. See `rank_exists_unique` and `cmp_iff_separating_stage`.
- [StrictHomogeneity/BoundedBoffa.lean](StrictHomogeneity/BoundedBoffa.lean) supplies the original model construction using bounded Separation.
- [Tableau.lean](Tableau.lean), [Ground.lean](Ground.lean) and [Clauses.lean](Clauses.lean) define signed proof trees and their initial sequents. [Realization.lean](Realization.lean), [TermModel.lean](TermModel.lean) and [Completeness.lean](Completeness.lean) prove soundness, completeness for countable signatures and finite support.
- [Consistency.lean](Consistency.lean) proves the implication by building a source model from consistency, applying the model transfer, and using soundness in NF. It also proves that a refutation of NF entails a refutation from a finite subset of the source.
- [TransferTests.lean](TransferTests.lean) and [Audits.lean](Audits.lean) contain the audit statements and stress tests. [BoffaMacLane.lean](BoffaMacLane.lean) imports the full project and prints the principal axiom dependencies.

## Reproduction

The [audit report](verification/AUDIT.md) explains the scope of the checks and the conventions for Rank and consistency. Run each workflow on a fresh copy if you want to preserve the original evidence. The scripts write new logs in place.

**Check the delivered files** from this directory using `sha256sum -c SHA256SUMS`. To cross-check the saved logs against the proof exports and sources, run `(cd verification && python3 check_results.py)`.

**Build the proof** with Lean 4.36.0 selected by `lean-toolchain`. Lake uses the pinned dependencies in `lake-manifest.json`. A new installation will need network access for the toolchain and dependencies.

```sh
lake exe cache get
lake build
```

**Replay the bundled exports** with `bash verify.sh replay`. This path does not require rebuilding Mathlib. For **a rebuild, new exports and fresh replays**, run `bash verify.sh rebuild` after fetching the Mathlib cache. The scripts assume a Linux host with Bash, Python 3, GNU coreutils, the full Lean 4.36.0 binary distribution, and Bubblewrap with usable user namespaces. Lake isolates its checkers. On this host, `verification/bwrap-private-run` adds a private temporary mount at `/run` so Lake can mount `/run/user`. No checker binary was modified.

A negative comparison and a prohibited-axiom test are expected to fail. The replay script checks the reasons for both rejections. A successful run finishes with the saved-results check. The archive includes the five exported proof files and excludes cached dependencies and build products.
