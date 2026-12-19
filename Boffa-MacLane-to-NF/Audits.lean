import Consistency
import RankExistence
import TransferTests

/-! # Boffa-MacLane to NF

A theorem for each audit. The sixth theorem isolates the sufficient hypotheses.
The transitive dependency check is independently run by verification/Inventory.lean.
-/
namespace BoffaAudit
open StrictHomogeneity StrictHomogeneity.MacLane StrictHomogeneity.DefinableMaps
open StrictHomogeneity.ExactFO StrictHomogeneity.WeakBoffa
open FirstOrder Language

/-- Exactly one binary membership symbol in NF, plus one unary shift in the source. -/
theorem language :
    (∀ s : (lang Empty).Symbols,
      s = .inl ⟨1, Fn.shift⟩ ∨ s = .inr ⟨2, RelationSymbol.membership⟩) ∧
    (∀ s : NFLanguage.Symbols, s = .inr ⟨2, RelationSymbol.membership⟩) :=
  ⟨source_symbols, target_symbols⟩

/-- Exact base semantics and a nonvacuous interpretation of strict rank. -/
theorem axiom_fidelity {M : Type} (E : M → M → Prop) :
    ((∀ φ ∈ base, φ.eval E Empty.elim Fin.elim0) ↔ BaseProperties E) ∧
    (BaseProperties E → (∀ x, ∃! r, RankOf E x r) ∧
      (∀ x y, cmp.eval E Empty.elim ![x,y] ↔
        ∃ r, Stage E r ∧ Included E x r ∧ ¬ Included E y r)) :=
  ⟨eval_base E, fun h => ⟨rank_exists_unique h, cmp_iff_separating_stage h⟩⟩

/-- Both schemes, including all finite tuples of parameters. -/
theorem schemes {M : Type} (E : M → M → Prop) (D : Type) [NFLanguage.Structure D] :
    (BaseProperties E → BoundedBoffa.BoundedSeparation E) ∧
    (D ⊨ NFTheory ↔
      (∀ a b : D, (∀ x, SemanticTests.R D x a ↔ SemanticTests.R D x b) → a = b) ∧
      (∀ n (φ : Fml Empty (n+1)), (∃ ρ, Typed none φ ρ) →
        ∀ w : Fin n → D, ∃ a : D, ∀ x : D,
          SemanticTests.R D x a ↔ φ.eval (SemanticTests.R D) Empty.elim (Fin.snoc w x))) :=
  ⟨BaseProperties.separation, SemanticTests.exact_target D⟩

/-- Extract the internal graph in the very same source structure. -/
theorem single_automorphism (hs : boffa.IsSatisfiable) :
    ∃ (D : Type) (_ : Nonempty D) (R : D → D → Prop) (h : BaseProperties R)
      (j : D ≃ D), (∀ x y, R (j x) (j y) ↔ R x y) ∧
        ScottShift h.pair (LowerRank R) j ∧
        ∃ a p g, IsPowerSet R p a ∧ CodedBijection h.pair (j a) p g := by
  obtain ⟨D,hd,R,h,j,hj,hsc⟩ := boffa_iff.mp hs
  exact ⟨D,hd,R,h,j,hj,hsc,SourceTests.extract_seed hj hsc⟩

/-- External natural-number levels. Neither external well-foundedness of E
nor the existence of an internal sequence of all levels is assumed. -/
theorem recursion {M : Type} {E : M → M → Prop} [Nonempty M]
    (h : BaseProperties E) (H : BoundedBoffa.Ascending E)
    {n : ℕ} (φ : Fml Empty (n+1)) (ht : ∃ ρ, Typed none φ ρ)
    (w : Fin n → H.Carrier 0) (k : ℕ) :
    ∃! s : H.Carrier (k+1), TransferTests.Represents H k s
      (fun x => φ.eval H.collapsed Empty.elim (Fin.snoc w x)) :=
  TransferTests.unique_at_every_level H h.ext h.separation φ ht w k

/-- The argument already works with the smaller bounded core. -/
theorem dependencies (S : Set (Fml Empty 0)) (c : Fml Empty 2)
    (h : BoundedBoffa.MinimalPure ⊆ S) :
    Ground.Consistent (BoffaOver S c) → Ground.Consistent NFTheory :=
  uniform_consistency S c ((SourceTests.core_iff S).mpr h)

/-- Concrete consistency implication and the finite support of a transferred
contradiction. Both statements concern inductively generated proofs. -/
theorem syntactic :
    (Ground.Consistent boffa → Ground.Consistent NFTheory) ∧
    (Ground.Derivation NFTheory [] →
      ∃ s : Finset (lang Empty).Sentence, (s : (lang Empty).Theory) ⊆ boffa ∧
        Ground.Derivation (s : (lang Empty).Theory) []) :=
  ⟨conNF_of_conBoffaMacLane, finite_contradiction_transfer⟩

end BoffaAudit
