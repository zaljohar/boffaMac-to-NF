# Boffa-MacLane to NF

**All five locks and all seven audits passed for this Lean 4.36.0 release.** The result is the forward relative-consistency implication

> Con(Boffa over Mac Lane without Choice plus Rank) → Con(NF).

The theorem is `StrictHomogeneity.MacLane.conNF_of_conBoffaMacLane` in [Consistency.lean](../Consistency.lean). Its sole hypothesis is consistency of the entire source, including the Boffa extension. Consistency means that no finite tableau refutation of the theory exists. The proof leaves source consistency open. It does not establish NF from Mac Lane alone.

## Five locks

The checks used fresh Lean 4.36 exports of the modular repository. [roots.txt](roots.txt) selects 58 theorems including the five original endpoints, the new results and the audit tests. [safe.txt](safe.txt) covers every safe declaration from all 42 project modules.

| Lock | Result | Evidence |
|---|---|---|
| 1. Lake comparator | **Pass** on 17 restated theorem types. The control that changes the main theorem to `True` was rejected by name. | [Comparison](comparison.log) · [control](negative.log) · [reference replay](challenge-paranoid.log) |
| 2. leanchecker-paranoid | **Pass** on the selected and full exports. Lean’s default kernel also accepted both. | [Selected](endpoints-paranoid.log) · [full](safe-paranoid.log) |
| 3. con-leche | **Pass** in verified mode. The checker reported 9,738 and 11,743 accepted declarations respectively. | [Selected](endpoints-paranoid.log) · [full](safe-paranoid.log) |
| 4. con-ron | **Pass** in verified mode with the same respective counts. | [Selected](endpoints-paranoid.log) · [full](safe-paranoid.log) |
| 5. Strict NanoDa and Lean4Lean | **Pass** on both. Lean4Lean reported 9,739 and 11,744 checked declarations. NanoDa separately ran with hard errors for unapproved axioms and rejected an empty allowlist. | [Strict selected](endpoints-strict.log) · [strict full](safe-strict.log) · [control](forbidden.log) · [full replay](safe-paranoid.log) |

The statement comparison uses a reference prepared and hashed for this review. The upload supplied no pre-existing frozen challenge. [Challenge.lean](Challenge.lean) states the expected types by hand. [Solution.lean](Solution.lean) inherits the actual theorem types directly from Lean’s environment. The two sides share definitions and some reference proofs use project results. Lock 1 checks the signatures against this specification. It supplies no historical evidence of a specification frozen before the original proof. The semantic checks below address the meaning of the shared definitions.

[Export inspection](inspect.log) found 10,625 and 12,766 named declaration records, respectively, including constructors, recursors and imported dependencies. Each checker counts inductive blocks and built-in declarations according to its own conventions. The independent name check confirms all 58 selected theorems and 1,977 safe project declarations are present. [Export hashes](exports.sha256) identify the actual files used.

## Seven audits

The seven named theorems in [Audits.lean](../Audits.lean) were each compiled, included in the selected export and replayed. The judgments below combine those proofs, the source review and the dependency checks.

| Audit | Result | Main check |
|---|---|---|
| 1. Language fidelity | **Pass** | `BoffaAudit.language` enumerates the nonlogical symbols. Equality is logical. NF has binary membership alone. The source adds just the unary shift. `SemanticTests.interpret` checks formula interpretation in arbitrary target structures. |
| 2. Axiom fidelity | **Pass** | `BoffaAudit.axiom_fidelity`, `MacLane.boffa_iff` and `MacLane.cardinal_iff` identify the base, strict rank comparison and complete Boffa extension. The comparison is fixed in the theorem. |
| 3. Full schemes | **Pass** | `BoffaAudit.schemes` and `SemanticTests.exact_target` cover pure bounded Separation and the exact NF target. Parameters are arbitrary finite tuples. Stratification uses integer levels with no upper bound. The tests cover repeated parameters, independent binder levels, a higher binder and rejection of Russell’s formula. |
| 4. One model and automorphism | **Pass** | `BoffaAudit.single_automorphism` extracts, in the same structure, one membership automorphism and a graph coding a bijection between j(a) and the model’s own power set of a. The graph is read on the indicated domain and codomain. |
| 5. Induction and recursion | **Pass** | `BoffaAudit.recursion` proves unique representation at every chosen finite level. The tower and syntax recursions run in Lean. Internal least stages use bounded Separation and the model’s internal well-order property. No external well-foundedness of membership, internal infinite tower, or object-theoretic Replacement is required. |
| 6. Axioms and dependencies | **Pass** | `BoffaAudit.dependencies` proves sufficiency of the smaller bounded core. [Inventory](inventory.log) and [traces](traces.log) confirm that the main theorem uses the bounded route, soundness and completeness. Only the three standard Lean axioms occur. |
| 7. Syntactic relative consistency | **Pass** | `BoffaAudit.syntactic` combines the consistency implication with transfer of an NF contradiction to a finite subset of source axioms. `MacLane.no_refutation_transfer` expands both sides to inductively generated proof trees. |

### What changed for audit 2

[MacLane.lean](../MacLane.lean) lists Extensionality, Empty Set, Pairing, Union, Power Set, Infinity by an inductive set, Foundation, Transitive Containment, every pure Δ₀ Separation instance, and Rank. Object-language Choice is absent. The three additional axioms require bijectivity of j, preservation and reflection of membership, and the Scott-cardinal shift with this same j. Separation has no shift symbol.

The Rank convention follows [M. Randall Holmes, *The usual model construction for NFU preserves information*, pp. 9–10](https://randall-holmes.github.io/Drafts/preserves3.pdf#page=9). A hierarchy inside the model is well-ordered by inclusion, starts at the empty set, takes power sets at immediate successors, and takes unions for internal subfamilies without a greatest member. Rank asserts that every set is included in some stage. [RankExistence.lean](../RankExistence.lean) proves that histories agree on an initial segment exhausting one of them, then obtains a unique least stage for each set. It proves that x has lower rank than y exactly when some stage contains x as a subset but fails to contain y as a subset. This rules out a vacuous comparison caused by a missing least stage.

### What changed for audit 7

[Tableau.lean](../Tableau.lean) defines a finite proof tree by four constructors for a forbidden initial pattern, opposite signs, a binary cut and a fresh witness. [Clauses.lean](../Clauses.lean) gives the syntactic patterns for theory membership, equality and congruence, atomic formulas, falsity, implication and universal quantification. Theory membership is the only nonlogical initial rule.

[Completeness.lean](../Completeness.lean) defines `Ground.Consistent T` as the absence of a derivation from the empty branch. Induction on the proof tree gives finite support. For a countable signature, saturation and a quotient of terms give a nonempty countable model of every consistent theory. The truth lemma covers all formulas. Soundness rules out a refutation of a satisfiable theory. Countability of both concrete signatures is proved in [Consistency.lean](../Consistency.lean).

The main proof applies completeness to the source, the bounded model transfer, then soundness to NF. It is a classical Lean metatheorem about finite proofs. It does not provide a computable proof translator or a Gödel coding in a specified weak arithmetic. A separate corollary yields a countable NF model under the same source consistency hypothesis.

## Trust and provenance

- [Tool versions and binary hashes](tools.log) record Lean 4.36.0. The [manifest](../lake-manifest.json) pins Mathlib to commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. [Lake traces](traces.log) check `--trust=0` and the compatibility option `backward.isDefEq.respectTransparency=false` for each project module.
- The [original-source comparison](source-review.log) records the upload digest and all 30 original Lean files. Twenty-nine are byte-identical. Two proof scripts in `CoherentTagged.lean` needed [tactic changes](compat.patch). The theorem statements and definitions there were preserved. The repository adds twelve proof, test and entry modules. The [build log](build.log) includes non-fatal linter and deprecation warnings.
- The inventory includes 1,104 theorems among 1,977 safe records. It lists 23 compiler-generated unsafe or partial companions separately and rejects dependence on them. No safe declaration reaches such a companion or `sorryAx`. The only axioms in the full dependency closure are `propext`, `Classical.choice` and `Quot.sound`. Lean’s classical choice operates in the metatheory.
- Lock and audit categories follow sections 4–5 of the [earlier verification rubric](https://drive.google.com/file/d/14pLzZTZ7d3M9opYFuuw2MJRVdziTfxDN/view), applied here to the uploaded project and its Lean 4.36 extension. The [reproduction instructions](../README.md) describe both fresh builds and replay of the bundled exports.
