import Ground

namespace Ground
open FirstOrder Language

variable {L : Language.{0,0}} {T : L.Theory} {P : Node L → Prop}

namespace TermQuotient

variable (h : Laws T P) {n k : ℕ}

/-- The equations accepted by the branch identify ground terms. -/
def setoidOf : Setoid (Terms L) where
  r s t := P (.eq s t)
  iseqv := h.eqv

abbrev Domain (h : Laws T P) := Quotient (setoidOf h)

def denote (t : Terms L) : Domain h := Quotient.mk (setoidOf h) t

theorem denote_eq (s t : Terms L) : denote h s = denote h t ↔ P (.eq s t) :=
  Quotient.eq

/-- Representatives are used for each argument. The two evaluation lemmas
below show that the interpretation respects every choice of representatives. -/
noncomputable local instance interpretation : L.Structure (Domain h) where
  funMap f a := denote h (.func f (fun i => (a i).out))
  RelMap r a := P (.rel r (fun i => (a i).out))

theorem eval_func (f : L.Functions k) (v : Env L k) :
    Structure.funMap f (fun i => denote h (v i)) = denote h (.func f v) := by
  apply (denote_eq h _ _).mpr
  exact h.func f _ _ (fun i => Quotient.mk_out (s := setoidOf h) (v i))

theorem eval_rel (r : L.Relations k) (v : Env L k) :
    Structure.RelMap r (fun i => denote h (v i)) ↔ P (.rel r v) :=
  h.rel r _ _ (fun i => Quotient.mk_out (s := setoidOf h) (v i))

theorem eval_term (w : Env L n) (t : L.Term (Empty ⊕ Fin n)) :
    t.realize (Sum.elim Empty.elim (denote h ∘ w)) = denote h (plug w t) := by
  induction t with
  | var x =>
    cases x with
    | inl e => exact e.elim
    | inr i => rfl
  | func f ts ih =>
    rw [Term.realize_func, funext ih]
    exact eval_func h f (fun i => plug w (ts i))

theorem snoc_denote (w : Env L n) (t : Terms L) :
    denote h ∘ Fin.snoc w t = Fin.snoc (denote h ∘ w) (denote h t) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

/-- Truth for every formula evaluated at an arbitrary tuple of ground terms.
A true universal formula is instantiated at every term. A false one has a
specific parameter witnessing its failure. -/
theorem truth (hw : ∀ a f, inst a = some f → ¬ P a → ∃ i, ¬ P (f i))
    (φ : Form L n) (w : Env L n) :
    φ.Realize Empty.elim (denote h ∘ w) ↔ P (.holds φ w) := by
  induction φ with
  | falsum => exact iff_of_false id (h.bot w)
  | equal s t =>
    rw [BoundedFormula.Realize, eval_term, eval_term, denote_eq]
    exact (h.eq w s t).symm
  | rel r ts =>
    rw [BoundedFormula.Realize, funext (fun i => eval_term h w (ts i))]
    exact (eval_rel h r (fun i => plug w (ts i))).trans (h.atom w r ts).symm
  | imp p q ihp ihq =>
    exact (imp_congr (ihp w) (ihq w)).trans (h.imp w p q).symm
  | all p ih =>
    rw [BoundedFormula.Realize]
    constructor
    · intro hall
      by_contra hn
      obtain ⟨i, hi⟩ := hw (.holds (.all p) w)
        (fun i => .holds p (Fin.snoc w (.var i))) rfl hn
      apply hi
      apply (ih (Fin.snoc w (.var i))).mp
      rw [snoc_denote]
      exact hall _
    · intro hp x
      obtain ⟨t, rfl⟩ := Quotient.mk_surjective x
      have ht := (ih (Fin.snoc w t)).mpr (h.all w p t hp)
      rw [snoc_denote] at ht
      exact ht

theorem models (hw : ∀ a f, inst a = some f → ¬ P a → ∃ i, ¬ P (f i)) :
    Domain h ⊨ T := by
  rw [Theory.model_iff]
  intro s hs
  rw [Sentence.Realize, Formula.Realize]
  suffices aux : ∀ (v : Empty → Domain h) (w : Fin 0 → Domain h),
      BoundedFormula.Realize s v w from aux _ _
  intro v w
  rw [Subsingleton.elim v Empty.elim, Subsingleton.elim w (denote h ∘ Fin.elim0)]
  exact (truth h hw s Fin.elim0).mpr (h.theory s hs)

end TermQuotient

/-- A witnessed branch yields a nonempty countable model. -/
theorem termModel [Countable L.Symbols] (h : Laws T P)
    (hw : ∀ a f, inst a = some f → ¬ P a → ∃ i, ¬ P (f i)) :
    ∃ M : Theory.ModelType.{0,0,0} T, Countable M := by
  let _ := TermQuotient.interpretation h
  have hM : TermQuotient.Domain h ⊨ T := TermQuotient.models h hw
  have : Nonempty (TermQuotient.Domain h) := ⟨TermQuotient.denote h (.var 0)⟩
  exact ⟨Theory.ModelType.of T (TermQuotient.Domain h),
    inferInstanceAs (Countable (TermQuotient.Domain h))⟩

end Ground
