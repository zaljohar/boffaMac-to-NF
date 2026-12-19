import MacLane
import Completeness

/-!
# Relative consistency of NF

Both sides use the finite refutation calculus, with the very same Mathlib
sentences as the model transfer. There is no encoding of j as an extra
relation in the target and no need for a separate reduct theorem.
-/
namespace StrictHomogeneity.MacLane
open FirstOrder Language ExactFO WeakBoffa

theorem source_symbols :
    ∀ s : (lang Empty).Symbols,
      s = .inl ⟨1, Fn.shift⟩ ∨ s = .inr ⟨2, RelationSymbol.membership⟩ := by
  rintro (⟨k, f⟩ | ⟨k, r⟩)
  · change Fn Empty k at f
    cases f with
    | named e => exact e.elim
    | shift => exact Or.inl rfl
  · change RelationSymbol k at r
    cases r
    exact Or.inr rfl

theorem target_symbols :
    ∀ s : NFLanguage.Symbols, s = .inr ⟨2, RelationSymbol.membership⟩ := by
  rintro (⟨k, f⟩ | ⟨k, r⟩)
  · exact Empty.elim f
  · change RelationSymbol k at r
    cases r
    rfl

theorem source_countable : Countable (lang Empty).Symbols := by
  let g : Bool → (lang Empty).Symbols
    | false => .inl ⟨1, Fn.shift⟩
    | true => .inr ⟨2, RelationSymbol.membership⟩
  have h : Function.Surjective g := by
    intro s
    rcases source_symbols s with h | h
    · exact ⟨false, h.symm⟩
    · exact ⟨true, h.symm⟩
  exact h.countable

theorem target_countable : Countable NFLanguage.Symbols := by
  let g : Unit → NFLanguage.Symbols := fun _ => .inr ⟨2, RelationSymbol.membership⟩
  have h : Function.Surjective g := fun s => ⟨(), (target_symbols s).symm⟩
  exact h.countable

attribute [local instance] source_countable target_countable

theorem source_consistency_iff :
    Ground.Consistent boffa ↔ boffa.IsSatisfiable :=
  Ground.consistent_iff_satisfiable

theorem target_consistency_iff :
    Ground.Consistent NFTheory ↔ NFTheory.IsSatisfiable :=
  Ground.consistent_iff_satisfiable

/-- The concrete implication, with no satisfiability, rank, comparison,
soundness or completeness hypotheses left to discharge. -/
theorem conNF_of_conBoffaMacLane :
    Ground.Consistent boffa → Ground.Consistent NFTheory :=
  fun h => Ground.soundness (modelTransfer (Ground.completeness h))

/-- Both consistency predicates written out to the inductive proof tree. -/
theorem no_refutation_transfer :
    (¬ Tableau.Refute (Ground.Bad boffa) Ground.supp Ground.inst []) →
    (¬ Tableau.Refute (Ground.Bad NFTheory) Ground.supp Ground.inst []) :=
  conNF_of_conBoffaMacLane

theorem countable_nf_of_conBoffaMacLane (h : Ground.Consistent boffa) :
    ∃ D : Theory.ModelType.{0,0,0} NFTheory, Countable D :=
  Ground.countable_model (conNF_of_conBoffaMacLane h)

/-- Also close the uniform theorem under the same proof calculus. -/
theorem uniform_consistency (S : Set (Fml Empty 0)) (c : Fml Empty 2)
    (hs : BoundedBoffa.Core S) (h : Ground.Consistent (BoffaOver S c)) :
    Ground.Consistent NFTheory :=
  Ground.soundness (BoundedBoffa.BoffaOver_to_NF S c hs (Ground.completeness h))

theorem finite_contradiction_transfer (h : Ground.Derivation NFTheory []) :
    ∃ s : Finset (lang Empty).Sentence, (s : (lang Empty).Theory) ⊆ boffa ∧
      Ground.Derivation (s : (lang Empty).Theory) [] := by
  have hb : Ground.Derivation boffa [] := by
    by_contra hn
    exact conNF_of_conBoffaMacLane hn h
  obtain ⟨s,hs,hu⟩ := Ground.finite_support hb
  exact ⟨s,hs,hu _ (Set.Subset.refl _)⟩

end StrictHomogeneity.MacLane
