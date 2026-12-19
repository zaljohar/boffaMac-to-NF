import StrictHomogeneity

/- Independent checks of the source theory from the uploaded project. -/
namespace SourceTests
open StrictHomogeneity StrictHomogeneity.DefinableMaps
open StrictHomogeneity.BoundedBoffa StrictHomogeneity.ExactFO
open StrictHomogeneity.ExactFO.Source FirstOrder Language

variable {M : Type} {E : M → M → Prop}

/-- The syntactic core says exactly that the displayed pure fragment is included. -/
theorem core_iff (S : Set (Fml Empty 0)) : Core S ↔ MinimalPure ⊆ S := by
  constructor
  · rintro ⟨he, hp, hw, hs⟩ _ (rfl | rfl | rfl | ⟨n, φ, hφ, rfl⟩)
    · exact he
    · exact hp
    · exact hw
    · exact hs n φ hφ
  · intro h
    exact ⟨h minimalCore.1, h minimalCore.2.1, h minimalCore.2.2.1,
      fun n φ hφ => h (minimalCore.2.2.2 n φ hφ)⟩

/-- Check the converse for all parameters and every bounded instance as well. -/
theorem minimal_iff (E : M → M → Prop) :
    (∀ φ ∈ MinimalPure, φ.eval E Empty.elim Fin.elim0) ↔
    Extensional E ∧ HasPairs E ∧ HasPowerSets E ∧ BoundedSeparation E := by
  constructor
  · intro h
    exact ⟨(eval_extensionality E).1 (h _ minimalCore.1),
      eval_pairingSentence.mp (h _ minimalCore.2.1),
      (eval_powerSetSentence E).1 (h _ minimalCore.2.2.1),
      boundedSeparation_of_axioms _ minimalCore.2.2.2 h⟩
  · rintro ⟨he, hp, hw, hs⟩ _ (rfl | rfl | rfl | ⟨n, φ, hφ, rfl⟩)
    · exact (eval_extensionality E).2 he
    · exact eval_pairingSentence.mpr hp
    · exact (eval_powerSetSentence E).2 hw
    · apply (eval_closeAll (separationOpen φ)).2
      intro v
      let w : Fin n → M := v ∘ Fin.castSucc
      have hv : Fin.snoc w (v (Fin.last n)) = v := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w]
      rw [← hv]
      exact (eval_separationOpen φ w _).2 (hs n φ hφ _ w)

/-- A genuine guard with an old free variable is permitted. -/
example : Delta0 (.all (.imp (.mem (.var 1) (.var 0)) .bot) : Fml Empty 1) :=
  .ball (.var 0) .bot

example : ¬ Delta0 (.all .bot : Fml Empty 0) := by
  intro h
  cases h

/-- Every guard must come from the context before the binder was added. -/
theorem guard_from_outer_context {n} (q : Fml Empty (n+1))
    (h : Delta0 (.all q)) : Nonempty (Atom Empty n) := by
  cases h with
  | ball a _ => exact ⟨a⟩

example : ¬ Delta0 (.all (.imp (.mem (.var 0) (.var 0)) .bot) : Fml Empty 0) := by
  intro h
  obtain ⟨a⟩ := guard_from_outer_context _ h
  cases a with
  | constant c => exact c.elim
  | var i => exact i.elim0

/-- The cardinal sentence has exactly the claimed relational semantics. -/
theorem cardinal_iff (M : Type) [(lang Empty).Structure M]
    (hp : HasPairs (rel (C := Empty) M)) (he : Extensional (rel (C := Empty) M))
    (cmp : Fml Empty 2) (j : M ≃ M) (hj : (⇑j) = shift (C := Empty) M) :
    M ⊨ cardinalAx cmp ↔
      ScottShift hp (fun x y => cmp.eval (rel (C := Empty) M) Empty.elim ![x,y]) j := by
  rw [sentence_eval]
  simp only [cardinalAx, sat_ex, sat_inf, sat_mem, sat_scottFO hp he, sat_powerFO,
    val_v, val_f, ScottShift, hj]
  rfl

/-- Prove both directions, including expansion of any given semantic witness. -/
theorem source_iff (S : Set (Fml Empty 0)) (cmp : Fml Empty 2) (hcore : Core S) :
    (WeakBoffa.BoffaOver S cmp).IsSatisfiable ↔ BoffaSatisfiableWithRank S cmp := by
  constructor
  · rintro ⟨M⟩
    let E := rel (C := Empty) M
    have hr {φ : (lang Empty).Sentence} (h : φ ∈ WeakBoffa.BoffaOver S cmp) : M ⊨ φ :=
      Theory.realize_sentence_of_mem _ h
    have hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0 :=
      fun φ h => (eval_pure φ).1 (hr (Or.inl ⟨φ,h,rfl⟩))
    have he := (eval_extensionality E).mp (hS _ hcore.1)
    have hp := (eval_pairingSentence (E := E)).mp (hS _ hcore.2.1)
    let j : M ≃ M := Equiv.ofBijective (shift (C := Empty) M)
      (eval_bijectiveAx.mp (hr (Or.inr (by simp))))
    refine ⟨M, inferInstance, E, hS, hp, j, ?_, ?_⟩
    · exact fun x y => (eval_automorphismAx.mp (hr (Or.inr (by simp))) x y).symm
    · exact (cardinal_iff M hp he cmp j rfl).mp (hr (Or.inr (by simp)))
  · rintro ⟨M, hM, E, hS, hp, j, hj, hsc⟩
    let inst : (lang Empty).Structure M := structureOn E Empty.elim j
    have he := (eval_extensionality E).mp (hS _ hcore.1)
    have model : M ⊨ WeakBoffa.BoffaOver S cmp := by
      apply (Theory.model_iff _).mpr
      rintro φ (⟨ψ,hψ,rfl⟩ | h)
      · exact (eval_pure ψ).mpr (hS ψ hψ)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl
        · exact eval_bijectiveAx.mpr j.bijective
        · exact eval_automorphismAx.mpr (fun x y => (hj x y).symm)
        · exact (cardinal_iff M hp he cmp j rfl).mpr hsc
    exact Theory.Model.isSatisfiable M

/-- Derive the coded bijection before invoking the hierarchy or the NF theorem. -/
theorem extract_seed {hp : HasPairs E} {j : M ≃ M} {cmp : M → M → Prop}
    (hj : ∀ x y, E (j x) (j y) ↔ E x y) (hs : ScottShift hp cmp j) :
    ∃ a p g, IsPowerSet E p a ∧ CodedBijection hp (j a) p g := by
  obtain ⟨κ, a, p, ha, _, hpower, hsc⟩ := hs
  have hja := (hj a κ).mpr ha
  obtain ⟨g, hg⟩ := ((hsc.2 (j a)).mp hja).1
  exact ⟨a, p, g, hpower, hg⟩

/-- A comparison true on every diagonal cannot represent strict rank. -/
theorem reflexive_impossible (S : Set (Fml Empty 0)) (hcore : Core S)
    (cmp : Fml Empty 2)
    (hcmp : ∀ (D : Type) (R : D → D → Prop) (x : D), cmp.eval R Empty.elim ![x,x]) :
    ¬ (WeakBoffa.BoffaOver S cmp).IsSatisfiable := by
  intro h
  obtain ⟨D, _, R, _, _, _, _, κ, a, _, ha, hsc, _⟩ := (source_iff S cmp hcore).mp h
  obtain ⟨ha', hmin⟩ := (hsc.2 a).mp ha
  exact hmin a ha' (hcmp D R a)

example : ¬ (WeakBoffa.BoffaOver MinimalPure (.equal (.var 0) (.var 1))).IsSatisfiable :=
  reflexive_impossible _ minimalCore _ (fun _ _ _ => rfl)

#print axioms core_iff
#print axioms minimal_iff
#print axioms cardinal_iff
#print axioms source_iff
#print axioms extract_seed
#print axioms reflexive_impossible

end SourceTests

/- Independent checks for the target in Boffa-MacLane to NF.
   These statements range over arbitrary structures for the target language.
   They assume no source model or properties of the proposed construction. -/

open FirstOrder Language StrictHomogeneity StrictHomogeneity.WeakBoffa
namespace SemanticTests

variable (D : Type) [NFLanguage.Structure D]

def R (x y : D) : Prop :=
  Structure.RelMap (L := NFLanguage) RelationSymbol.membership ![x, y]

-- Check formula interpretation directly for an arbitrary Mathlib structure.
theorem interpret {n : ℕ} (φ : Fml Empty n) (w : Fin n → D) :
    (nfFormula φ).Realize Empty.elim w ↔ φ.eval (R D) Empty.elim w := by
  have atom {m : ℕ} (a : Atom Empty m) (v : Fin m → D) :
      (nfAtom a).realize (Sum.elim Empty.elim v) = a.eval Empty.elim v := by
    cases a with
    | var => rfl
    | constant c => exact c.elim
  induction φ with
  | bot => rfl
  | equal a b => simp only [nfFormula, BoundedFormula.Realize, Fml.eval, atom]
  | mem a b =>
    change Structure.RelMap (L := NFLanguage) RelationSymbol.membership
        (fun i => (![nfAtom a, nfAtom b] i).realize (Sum.elim Empty.elim w)) ↔ _
    have hv : (fun i => (![nfAtom a, nfAtom b] i).realize (Sum.elim Empty.elim w)) =
        ![a.eval Empty.elim w, b.eval Empty.elim w] := by
      funext i
      fin_cases i <;> simp [atom]
    rw [hv]
    rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | all _ ih => exact forall_congr' (fun x => ih (Fin.snoc w x))

theorem sentence (σ : Fml Empty 0) :
    D ⊨ nfFormula σ ↔ σ.eval (R D) Empty.elim Fin.elim0 := by
  have h₁ : (default : Fin 0 → D) = Fin.elim0 := Subsingleton.elim _ _
  have h₂ : (default : Empty → D) = Empty.elim := Subsingleton.elim _ _
  rw [Sentence.Realize, Formula.Realize, h₁, h₂]
  exact interpret D σ Fin.elim0

-- Check the order of all quantifiers, including the fresh witness.
theorem schema {n : ℕ} (φ : Fml Empty (n+1)) :
    D ⊨ nfFormula (compSentence φ) ↔
      ∀ w : Fin n → D, ∃ a : D, ∀ x : D,
        R D x a ↔ φ.eval (R D) Empty.elim (Fin.snoc w x) := by
  rw [sentence, compSentence, eval_closeAll]
  exact forall_congr' (eval_compOpen (R D) φ)

-- Both directions, without assuming even a nonempty carrier.
theorem exact_target :
    D ⊨ NFTheory ↔
      (∀ a b : D, (∀ x, R D x a ↔ R D x b) → a = b) ∧
      (∀ n (φ : Fml Empty (n+1)), (∃ ρ, Typed none φ ρ) →
        ∀ w : Fin n → D, ∃ a : D, ∀ x : D,
          R D x a ↔ φ.eval (R D) Empty.elim (Fin.snoc w x)) := by
  rw [Theory.model_iff]
  constructor
  · intro h
    constructor
    · exact (eval_extensionality (R D)).mp ((sentence D _).mp
        (h _ ⟨_, NFAxiom.ext, rfl⟩))
    · intro n φ hφ
      exact (schema D φ).mp (h _ ⟨_, NFAxiom.comp φ hφ, rfl⟩)
  · rintro ⟨he, hc⟩ _ ⟨σ, hσ, rfl⟩
    cases hσ with
    | ext => exact (sentence D _).mpr ((eval_extensionality (R D)).mpr he)
    | comp φ hφ => exact (schema D φ).mpr (hc _ φ hφ)

variable {D} (h : D ⊨ NFTheory)
include h

theorem empty_set : ∃ a, ∀ x, ¬ R D x a := by
  simpa [Fml.eval] using
    ((exact_target D).mp h).2 0 .bot ⟨fun _ => 0, trivial⟩ Fin.elim0

theorem universal_set : ∃ a, ∀ x, R D x a := by
  simpa [Fml.eval, Atom.eval] using
    ((exact_target D).mp h).2 0 (.equal (.var 0) (.var 0)) ⟨fun _ => 0, rfl⟩ Fin.elim0

theorem singleton_set (p : D) : ∃ a, ∀ x, R D x a ↔ x = p := by
  simpa [Fml.eval, Atom.eval, Fin.snoc] using
    ((exact_target D).mp h).2 1 (.equal (.var 1) (.var 0)) ⟨fun _ => 0, rfl⟩ ![p]

theorem complement (p : D) : ∃ a, ∀ x, R D x a ↔ ¬ R D x p := by
  simpa [Fml.eval, Atom.eval, Fin.snoc] using
    ((exact_target D).mp h).2 1 (.neg (.mem (.var 1) (.var 0)))
      ⟨![1, 0], Fml.typed_neg (by simp [Typed])⟩ ![p]

-- A binder one level above x is essential to this instance's typing.
theorem higher_binder (p : D) :
    ∃ a, ∀ x, R D x a ↔ ∀ y, R D x y → R D p y := by
  let φ : Fml Empty 2 :=
    .all (.imp (.mem (.var 1) (.var 2)) (.mem (.var 0) (.var 2)))
  have ht : Typed none φ (fun _ => -2) := by
    refine ⟨-1, trivial, ?_, ?_⟩ <;> simp [Typed, Fin.snoc]
  simpa [φ, Fml.eval, Atom.eval, Fin.snoc] using
    ((exact_target D).mp h).2 1 φ ⟨_, ht⟩ ![p]

-- Parameter slots 0 and 2 take the same value at different types.
-- Slot 1 is ignored. Slot 3 holds the element being tested.
theorem repeated_parameter (p q : D) :
    ∃ a, ∀ x, R D x a ↔ (x = p → R D x p) := by
  let φ : Fml Empty 4 :=
    .imp (.equal (.var 3) (.var 0)) (.mem (.var 3) (.var 2))
  have ht : Typed none φ ![0, -5, 1, 0] := by
    simp [φ, Typed]
  exact ((exact_target D).mp h).2 3 φ ⟨_, ht⟩ ![p, q, p]

-- The external carrier cannot be finite, since singletons miss the empty set.
theorem infinite_carrier : Infinite D := by
  obtain ⟨e, he⟩ := empty_set h
  choose s hs using singleton_set h
  have hi : Function.Injective s := by
    intro x y hxy
    exact (hs y x).mp (hxy ▸ (hs x x).mpr rfl)
  apply not_finite_iff_infinite.mp
  intro hfin
  obtain ⟨p, hp⟩ := Finite.surjective_of_injective hi e
  exact he p (hp ▸ (hs p p).mpr rfl)

omit h

theorem russell_rejected :
    ¬ ∃ ρ, Typed none (.neg (.mem (.var 0) (.var 0)) : Fml Empty 1) ρ := by
  rintro ⟨ρ, hρ⟩
  have hh : ρ 0 = ρ 0 + 1 := hρ.1
  omega

theorem conflicting_levels_rejected :
    ¬ ∃ ρ, Typed none
      (.imp (.equal (.var 0) (.var 1)) (.mem (.var 0) (.var 1)) : Fml Empty 2) ρ := by
  rintro ⟨ρ, hρ⟩
  have he : ρ 0 = ρ 1 := hρ.1
  have hm : ρ 1 = ρ 0 + 1 := hρ.2
  omega

#print axioms exact_target
#print axioms infinite_carrier
#print axioms higher_binder
#print axioms repeated_parameter
#print axioms russell_rejected

end SemanticTests

namespace TransferTests
open StrictHomogeneity
variable {M : Type} {E : M → M → Prop} (H : BoundedBoffa.Ascending E)

-- These tests compare sets at different levels only after transport.
def Represents (k : ℕ) (s : H.Carrier (k+1)) (P : H.Carrier 0 → Prop) : Prop :=
  ∀ x, E (H.walk k x).val s.val ↔ P x

theorem pullback (k : ℕ) (s : H.Carrier (k+1)) (P : H.Carrier 0 → Prop)
    (hs : Represents H k s P) (x : H.Carrier 0) :
    H.collapsed x ((H.walk (k+1)).symm s) ↔ P x := by
  rw [← H.walk_mem k, Equiv.apply_symm_apply]
  exact hs x

theorem same_witness (he : Extensional E) (k l : ℕ)
    (s : H.Carrier (k+1)) (t : H.Carrier (l+1)) (P : H.Carrier 0 → Prop)
    (hs : Represents H k s P) (ht : Represents H l t P) :
    (H.walk (k+1)).symm s = (H.walk (l+1)).symm t := by
  apply H.extensionality he
  intro x
  exact (pullback H k s P hs x).trans (pullback H l t P ht x).symm

-- Test actual Separation at a positive level. The element is at k+1 and
-- the set cut out by the predicate is at k+2. This uses no NF premise.
theorem nonzero_pullback [Nonempty M] (sep : BoundedBoffa.BoundedSeparation E)
    (k : ℕ) (ψ : Fml M 1) (dψ : BoundedBoffa.Delta0 ψ) :
    ∃ s : H.Carrier (k+2),
      Represents H (k+1) s (fun x => ψ.eval E id ![(H.walk (k+1) x).val]) ∧
      ∀ x, H.collapsed x ((H.walk (k+2)).symm s) ↔
        ψ.eval E id ![(H.walk (k+1) x).val] := by
  obtain ⟨a, ha⟩ := BoundedBoffa.paramSeparation sep ψ (H.B (k+1)) dψ
  have hp : E a (H.B (k+2)) := (H.power (k+1) a).mpr (fun x hx => ((ha x).mp hx).1)
  let s : H.Carrier (k+2) := ⟨a, hp⟩
  have hs : Represents H (k+1) s (fun x => ψ.eval E id ![(H.walk (k+1) x).val]) := by
    intro x
    exact (ha _).trans (and_iff_right (H.walk (k+1) x).property)
  exact ⟨s, hs, pullback H (k+1) s _ hs⟩

-- Every stratified instance, with its parameter tuple fixed, has a unique
-- representative one level above any chosen element level.
theorem unique_at_every_level [Nonempty M] (he : Extensional E)
    (sep : BoundedBoffa.BoundedSeparation E)
    {n : ℕ} (φ : Fml Empty (n+1)) (ht : ∃ ρ, Typed none φ ρ)
    (w : Fin n → H.Carrier 0) (k : ℕ) :
    ∃! s : H.Carrier (k+1), Represents H k s
      (fun x => φ.eval H.collapsed Empty.elim (Fin.snoc w x)) := by
  obtain ⟨a, ha⟩ := H.comprehension sep n φ ht w
  have hs : Represents H k (H.walk (k+1) a)
      (fun x => φ.eval H.collapsed Empty.elim (Fin.snoc w x)) :=
    fun x => (H.walk_mem k x a).trans (ha x)
  refine ⟨_, hs, ?_⟩
  intro t h
  exact (H.walk (k+1)).symm.injective (same_witness H he k k t _ _ h hs)

-- The same binder position in separate branches can have different levels.
theorem independent_binders :
    Typed none (.imp (.all (.mem (.var 0) (.var 1)))
                     (.all (.mem (.var 1) (.var 0))) : Fml Empty 1) (fun _ => 0) := by
  refine ⟨⟨1, trivial, ?_⟩, ⟨-1, trivial, ?_⟩⟩ <;> simp [Typed, Fin.snoc]

#print axioms pullback
#print axioms same_witness
#print axioms nonzero_pullback
#print axioms unique_at_every_level
#print axioms independent_binders

end TransferTests
