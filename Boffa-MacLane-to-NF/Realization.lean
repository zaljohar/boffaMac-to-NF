import Ground

namespace Ground
open FirstOrder Language

variable {L : Language.{0,0}} {n : ℕ}

-- Keep the support of the whole tuple, including unused arguments.
def supp : Node L → Finset ℕ
  | .eq s t => s.varFinset ∪ t.varFinset
  | .rel _ ts => Finset.univ.biUnion fun j => (ts j).varFinset
  | .holds _ w => Finset.univ.biUnion fun j => (w j).varFinset

variable {M : Type} [L.Structure M]

private def tuple (v : ℕ → M) (w : Env L n) : Fin n → M :=
  fun j => (w j).realize v

def realizes (v : ℕ → M) : Node L → Prop
  | .eq s t => s.realize v = t.realize v
  | .rel r ts => Structure.RelMap r (tuple v ts)
  | .holds φ w => BoundedFormula.Realize φ Empty.elim (tuple v w)

private theorem tuple_snoc (v : ℕ → M) (w : Env L n) (t : Terms L) :
    tuple v (Fin.snoc w t) = Fin.snoc (tuple v w) (t.realize v) := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [tuple]

private theorem realize_plug (v : ℕ → M) (w : Env L n)
    (t : L.Term (Empty ⊕ Fin n)) :
    (plug w t).realize v = t.realize (Sum.elim Empty.elim (tuple v w)) := by
  rw [plug, Term.realize_subst]
  apply congrArg (fun u => t.realize u)
  funext j
  cases j with
  | inl e => exact e.elim
  | inr _ => rfl

theorem laws {L : Language.{0,0}} {T : L.Theory} {M : Type} [L.Structure M] [M ⊨ T]
    (v : ℕ → M) : Laws T (realizes v) := by
  constructor
  · intro s hs
    have h : M ⊨ s := Theory.realize_sentence_of_mem T hs
    rw [Sentence.Realize, Formula.Realize] at h
    rw [entry, realizes]
    rwa [show (default : Empty → M) = Empty.elim from Subsingleton.elim _ _,
      show (default : Fin 0 → M) = tuple v (L := L) Fin.elim0 from Subsingleton.elim _ _] at h
  · exact ⟨fun _ => rfl, fun h => Eq.symm h, fun h₁ h₂ => Eq.trans h₁ h₂⟩
  · intro k f u w h
    exact congrArg (Structure.funMap f) (show tuple v u = tuple v w from funext h)
  · intro k r u w h
    exact iff_of_eq (congrArg (Structure.RelMap r) (show tuple v u = tuple v w from funext h))
  · intro n w h
    exact h
  · intro n w s t
    simp only [realizes, BoundedFormula.Realize, realize_plug]
  · intro n k w r ts
    simp only [realizes, BoundedFormula.Realize]
    apply iff_of_eq
    apply congrArg (Structure.RelMap r)
    funext j
    exact (realize_plug v w (ts j)).symm
  · intro n w p q
    rfl
  · intro n w p t h
    rw [realizes, tuple_snoc]
    exact h (t.realize v)

private theorem term_local (v w : ℕ → M) (t : Terms L)
    (h : ∀ i ∈ t.varFinset, v i = w i) : t.realize v = t.realize w := by
  induction t with
  | var i => exact h i (by simp [Term.varFinset])
  | func f ts ih =>
    apply congrArg (Structure.funMap f)
    funext j
    exact ih j (fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩))

private theorem tuple_local (v w : ℕ → M) (ts : Env L n)
    (h : ∀ i ∈ Finset.univ.biUnion (fun j => (ts j).varFinset), v i = w i) :
    tuple v ts = tuple w ts := by
  funext j
  exact term_local v w (ts j)
    (fun i hi => h i (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩))

theorem locality (v w : ℕ → M) (a : Node L) (h : ∀ i ∈ supp a, v i = w i) :
    realizes v a ↔ realizes w a := by
  cases a with
  | eq s t =>
    rw [realizes, realizes,
      term_local v w s (fun i hi => h i (Finset.mem_union_left _ hi)),
      term_local v w t (fun i hi => h i (Finset.mem_union_right _ hi))]
  | rel r ts => rw [realizes, realizes, tuple_local v w ts h]
  | holds φ ts => rw [realizes, realizes, tuple_local v w ts h]

theorem witness (v : ℕ → M) (a : Node L) (f : ℕ → Node L) (hi : inst a = some f)
    (h : ¬ realizes v a) (i : ℕ) (fr : i ∉ supp a) :
    ∃ x, ¬ realizes (Function.update v i x) (f i) := by
  cases a with
  | eq => contradiction
  | rel => contradiction
  | holds φ ts =>
    cases φ with
    | falsum | equal | rel | imp => contradiction
    | all φ =>
      cases Option.some.inj hi
      rw [realizes, BoundedFormula.Realize] at h
      obtain ⟨x, hx⟩ := not_forall.mp h
      have ht : tuple (Function.update v i x) ts = tuple v ts := by
        apply tuple_local
        intro j hj
        have hji : j ≠ i := by
          rintro rfl
          exact fr hj
        exact Function.update_of_ne hji _ _
      refine ⟨x, ?_⟩
      rw [realizes, tuple_snoc, ht, Term.realize_var, Function.update_self]
      exact hx

end Ground
