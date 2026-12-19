import Clauses
import TermModel
import Realization

/-!
# Finitary first-order consistency

The definition of consistency mentions only proof syntax. A proof is a finite
tree in the signed tableau calculus. Each branch is a finite list and each
nonlogical initial pattern uses one sentence of the theory. The model
characterization is a theorem proved below for countable signatures.
-/

namespace Ground
open FirstOrder Language Tableau
variable {L : Language.{0,0}} {T : L.Theory}

abbrev Derivation (T : L.Theory) (Γ : List (Bool × Node L)) : Prop :=
  Refute (Bad T) supp inst Γ

def Consistent (T : L.Theory) : Prop := ¬ Derivation T []

/-- Preserve each initial pattern in every theory containing its finite support. -/
theorem bad_finite {Δ : List (Bool × Node L)} (h : Bad T Δ) :
    ∃ s : Finset L.Sentence, (s : L.Theory) ⊆ T ∧
      ∀ U : L.Theory, (s : L.Theory) ⊆ U → Bad U Δ := by
  classical
  cases h with
  | source a ha =>
    refine ⟨{a}, by simpa using ha, ?_⟩
    exact fun U hu => .source a (hu (by simp))
  | refl x => exact ⟨∅, by simp, fun _ _ => .refl x⟩
  | symm x y => exact ⟨∅, by simp, fun _ _ => .symm x y⟩
  | trans x y z => exact ⟨∅, by simp, fun _ _ => .trans x y z⟩
  | func f u v => exact ⟨∅, by simp, fun _ _ => .func f u v⟩
  | rel r u v => exact ⟨∅, by simp, fun _ _ => .rel r u v⟩
  | bot w => exact ⟨∅, by simp, fun _ _ => .bot w⟩
  | eq w x y b => exact ⟨∅, by simp, fun _ _ => .eq w x y b⟩
  | atom w r ts b => exact ⟨∅, by simp, fun _ _ => .atom w r ts b⟩
  | mp w p q => exact ⟨∅, by simp, fun _ _ => .mp w p q⟩
  | impLeft w p q => exact ⟨∅, by simp, fun _ _ => .impLeft w p q⟩
  | impRight w p q => exact ⟨∅, by simp, fun _ _ => .impRight w p q⟩
  | all w p t => exact ⟨∅, by simp, fun _ _ => .all w p t⟩

/-- A proof uses finitely many assumptions, even for an infinite scheme. -/
theorem finite_support {Γ : List (Bool × Node L)} (h : Derivation T Γ) :
    ∃ s : Finset L.Sentence, (s : L.Theory) ⊆ T ∧
      ∀ U : L.Theory, (s : L.Theory) ⊆ U → Derivation U Γ := by
  classical
  induction h with
  | clash hb sub =>
    obtain ⟨s, hs, hu⟩ := bad_finite hb
    exact ⟨s, hs, fun U hU => .clash (hu U hU) sub⟩
  | opposite a b =>
    exact ⟨∅, by simp, fun _ _ => .opposite a b⟩
  | cut a _ _ hp hn =>
    obtain ⟨s,hs,hu⟩ := hp
    obtain ⟨t,ht,hv⟩ := hn
    refine ⟨s ∪ t, by rw [Finset.coe_union]; exact Set.union_subset hs ht, ?_⟩
    intro U hU
    rw [Finset.coe_union] at hU
    exact .cut a (hu U (Set.Subset.trans Set.subset_union_left hU))
      (hv U (Set.Subset.trans Set.subset_union_right hU))
  | witness neg hi i fresh _ ih =>
    obtain ⟨s,hs,hu⟩ := ih
    exact ⟨s, hs, fun U hU => .witness neg hi i fresh (hu U hU)⟩

theorem consistent_iff_finite :
    Consistent T ↔ ∀ s : Finset L.Sentence, (s : L.Theory) ⊆ T → Consistent (s : L.Theory) := by
  constructor
  · intro h s hs p
    obtain ⟨_, ht, hu⟩ := finite_support p
    exact h (hu T (ht.trans hs))
  · intro h p
    obtain ⟨s,hs,hu⟩ := finite_support p
    exact h s hs (hu _ (Set.Subset.refl _))

/-- Soundness requires no countability hypothesis. -/
theorem soundness (h : T.IsSatisfiable) : Consistent T := by
  obtain ⟨D⟩ := h
  exact Tableau.sound (realizes (L := L) (M := D))
    (fun v => (laws (T := T) v).avoid) locality witness

/-- The Henkin construction interprets all sentences of T in a countable
nonempty quotient of the terms with fresh parameters. -/
theorem countable_model [Countable L.Symbols] (h : Consistent T) :
    ∃ D : Theory.ModelType.{0,0,0} T, Countable D := by
  obtain ⟨P,hP,hw⟩ := Tableau.saturate h
  exact termModel (laws_of_avoid hP) hw

theorem completeness [Countable L.Symbols] (h : Consistent T) : T.IsSatisfiable := by
  obtain ⟨D,_⟩ := countable_model h
  exact ⟨D⟩

theorem consistent_iff_satisfiable [Countable L.Symbols] :
    Consistent T ↔ T.IsSatisfiable :=
  ⟨completeness, soundness⟩

/-- A direct negative control. The singleton theory containing falsum
has a two-branch refutation without using completeness. -/
theorem refute_falsum (h : (BoundedFormula.falsum : L.Sentence) ∈ T) : Derivation T [] := by
  refine .cut (entry (.falsum : L.Sentence)) ?_ ?_
  · exact .clash (.bot Fin.elim0) (by intro q hq; exact hq)
  · exact .clash (.source _ h) (by intro q hq; exact hq)

end Ground
