# Boffa-MacLane to NF

**Independent Lean 4.36.0 rebuild passed all five locks and all seven audits. All 17 frozen statements were preserved.**

The input was `Boffa-MacLane-to-NF-Lean-4.36.zip`, SHA-256 `61fbdc7c88b2c08dbb9bfb3d79c19cc72a1751d062bbd3fce31aa7e207b29900`. Its 93 manifest entries passed verification. A fresh extraction, with no previous project build products, compiled all 42 modules at trust level zero. The build reused cached external dependencies at the nine pinned Git revisions, including Mathlib v4.36.0. The dependency check found no tracked changes in those packages.

## Frozen statements and reproducibility

The rebuild used the reference supplied in the Lean 4.36 ZIP. All comparison inputs retained their original checksums. All five new proof exports were **byte-for-byte identical** to their counterparts in the ZIP. These were the reference, solution, deliberately changed control, 58 selected theorem roots and all 1,977 safe project declarations. The original and fresh dependency inventories also matched.

A separate check traced every solution alias to its intended theorem and compared types in each export before and after the rebuild. All 17 matched exactly, including bound names and binder information. Two shift theorems use different generated names for local variables across different export contexts. Those same names already appeared in their respective ZIP files. The comparison found no change between builds.

## Five locks

| Lock | Outcome | New evidence |
|---|---|---|
| 1. Lake comparator | **Pass** on all 17 statements. Substituting `True` for the main theorem was rejected at `Frozen.concrete`. | `comparison.log`, `negative.log`, `challenge-paranoid.log` |
| 2. leanchecker-paranoid | **Pass** on the selected and full exports. The default Lean kernel also accepted both. | `endpoints-paranoid.log`, `safe-paranoid.log` |
| 3. con-leche | **Pass** in verified mode on both exports. | 9,738 and 11,743 accepted declarations |
| 4. con-ron | **Pass** in verified mode on both exports. | 9,738 and 11,743 accepted declarations |
| 5. NanoDa and Lean4Lean | **Pass** on both exports. Strict NanoDa rejected the empty axiom allowlist. | `endpoints-strict.log`, `safe-strict.log`, `forbidden.log` and both paranoid logs |

## Seven audits

Each audit theorem in `Audits.lean` compiled and appeared in both project exports. The semantic review also checked the definitions and supporting proofs.

| Audit | Outcome |
|---|---|
| 1. Language | **Pass.** NF has logical equality and binary membership. Only the source adds a unary shift. |
| 2. Axioms | **Pass.** The concrete theory fixes Mac Lane without Choice, the internal hierarchy formulation of Rank and all three Boffa clauses. Least ranks exist uniquely within the specified base. |
| 3. Schemes | **Pass.** Pure bounded Separation and all finitary stratified NF comprehension instances with parameters are covered. |
| 4. One model and automorphism | **Pass.** One automorphism supplies the internal bijection code on the specified domain and codomain. |
| 5. Recursion | **Pass.** The tower uses external natural-number recursion. The argument requires no externally well-founded source membership relation. |
| 6. Dependencies | **Pass.** The inventory covered 1,104 theorems. No safe declaration depended on an unsafe or partial declaration or on `sorryAx`. Only `propext`, `Classical.choice` and `Quot.sound` occurred. |
| 7. Syntactic consistency | **Pass.** Consistency means absence of finite tableau refutations. The proof includes soundness, completeness for countable signatures and finite support. |

**Scope.** The result remains conditional on consistency of the full Boffa extension. Source consistency itself is left open. The reference and solution share project definitions. This rebuild independently checks reproducibility against the existing specification.

The evidence archive contains the verification logs under `verification/`, the independent checks in `typecheck.py` and `check_build.py`, and reproduction details in `method.md`.
