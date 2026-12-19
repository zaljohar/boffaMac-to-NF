import Ground
import Tableau

/- A closed branch contains an instance of a forbidden finite pattern.
The only nonlogical patterns come from an actual member of T. -/
namespace Ground
open FirstOrder Language Tableau
variable {L : Language.{0,0}} {n k : ℕ}

instance : Nonempty (Node L) := ⟨.eq (.var 0) (.var 0)⟩

instance [Countable L.Symbols] : Countable (Node L) := by
  have : Countable (Σ k, L.Relations k) :=
    @Function.Injective.countable _ _ (inferInstance : Countable L.Symbols) _ Sum.inr_injective
  let D := ((Terms L × Terms L) ⊕
    ((Σ R : (Σ k, L.Relations k), Env L R.1) ⊕
    (Σ p : (Σ n, L.BoundedFormula Empty n), Env L p.1)))
  let g : D → Node L
    | .inl (x,y) => .eq x y
    | .inr (.inl ⟨⟨_,r⟩,v⟩) => .rel r v
    | .inr (.inr ⟨⟨_,p⟩,v⟩) => .holds p v
  have h : Function.Surjective g := by
    rintro (⟨x,y⟩ | ⟨r,v⟩ | ⟨p,v⟩)
    · exact ⟨.inl (x,y),rfl⟩
    · exact ⟨.inr (.inl ⟨⟨_,r⟩,v⟩),rfl⟩
    · exact ⟨.inr (.inr ⟨⟨_,p⟩,v⟩),rfl⟩
  exact h.countable

def pointwise (u v : Env L k) : List (Bool × Node L) :=
  List.ofFn fun i => (true, .eq (u i) (v i))

inductive Bad (T : L.Theory) : List (Bool × Node L) → Prop where
  | source (s : L.Sentence) (hs : s ∈ T) : Bad T [(false,entry s)]
  | refl (s : Terms L) : Bad T [(false,.eq s s)]
  | symm (s t : Terms L) : Bad T [(true,.eq s t),(false,.eq t s)]
  | trans (s t u : Terms L) : Bad T [(true,.eq s t),(true,.eq t u),(false,.eq s u)]
  | func {k : ℕ} (f : L.Functions k) (u v : Env L k) :
      Bad T ((false,.eq (.func f u) (.func f v)) :: pointwise u v)
  | rel {k : ℕ} (r : L.Relations k) (u v : Env L k) :
      Bad T ((true,.rel r u) :: (false,.rel r v) :: pointwise u v)
  | bot {n : ℕ} (w : Env L n) : Bad T [(true,.holds .falsum w)]
  | eq {n : ℕ} (w : Env L n) (s t : L.Term (Empty ⊕ Fin n)) (b : Bool) :
      Bad T [(b,.holds (.equal s t) w),(!b,.eq (plug w s) (plug w t))]
  | atom {n k : ℕ} (w : Env L n) (r : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)) (b : Bool) :
      Bad T [(b,.holds (.rel r ts) w),(!b,.rel r (fun i => plug w (ts i)))]
  | mp {n : ℕ} (w : Env L n) (p q : Form L n) :
      Bad T [(true,.holds (.imp p q) w),(true,.holds p w),(false,.holds q w)]
  | impLeft {n : ℕ} (w : Env L n) (p q : Form L n) :
      Bad T [(false,.holds (.imp p q) w),(false,.holds p w)]
  | impRight {n : ℕ} (w : Env L n) (p q : Form L n) :
      Bad T [(false,.holds (.imp p q) w),(true,.holds q w)]
  | all {n : ℕ} (w : Env L n) (p : Form L (n+1)) (t : Terms L) :
      Bad T [(true,.holds (.all p) w),(false,.holds p (Fin.snoc w t))]

variable {T : L.Theory} {P : Node L → Prop}
@[simp] theorem fitsNil : Fits P [] := by simp [Fits]
@[simp] theorem fitsPos (a : Node L) (l : List (Bool × Node L)) :
    Fits P ((true,a)::l) ↔ P a ∧ Fits P l := by
  simp [Fits]
@[simp] theorem fitsNeg (a : Node L) (l : List (Bool × Node L)) :
    Fits P ((false,a)::l) ↔ ¬P a ∧ Fits P l := by
  simp [Fits]
@[simp] theorem fitsPointwise (u v : Env L k) :
    Fits P (pointwise u v) ↔ ∀ i, P (.eq (u i) (v i)) := by
  simp [Fits, pointwise]

theorem Laws.avoid (h : Laws T P) : ∀ Γ, Bad T Γ → ¬ Fits P Γ := by
  intro Γ hΓ
  cases hΓ with
  | source s hs => simp [h.theory s hs]
  | refl s => simp [h.eqv.refl s]
  | symm s t => simpa using (show P (.eq s t) → P (.eq t s) from h.eqv.symm)
  | trans s t u =>
    simpa using (show P (.eq s t) → P (.eq t u) → P (.eq s u) from h.eqv.trans)
  | func f u v =>
    simp only [fitsNeg, fitsPointwise]
    exact fun q => q.1 (h.func f u v q.2)
  | rel r u v =>
    simp only [fitsPos, fitsNeg, fitsPointwise]
    exact fun q => q.2.1 ((h.rel r u v q.2.2).mp q.1)
  | bot w => simp [h.bot w]
  | eq w s t b => cases b <;> simp [h.eq w s t]
  | atom w r ts b => cases b <;> simp [h.atom w r ts]
  | mp w p q => simp [h.imp w p q]
  | impLeft w p q => simp [h.imp w p q]; exact fun hp _ => hp
  | impRight w p q => simp [h.imp w p q]
  | all w p t => simpa using h.all w p t

theorem laws_of_avoid (h : ∀ Γ, Bad T Γ → ¬ Fits P Γ) : Laws T P := by
  classical
  have hs (s t : Terms L) : P (.eq s t) → P (.eq t s) := by
    simpa using h _ (.symm s t)
  have hr {k : ℕ} (r : L.Relations k) (u v : Env L k)
      (he : ∀ i, P (.eq (u i) (v i))) (hu : P (.rel r u)) : P (.rel r v) := by
    by_contra hv
    exact h _ (.rel r u v) (by simp only [fitsPos, fitsNeg, fitsPointwise]; exact ⟨hu,hv,he⟩)
  constructor
  · intro s hs'
    simpa using h _ (.source s hs')
  · refine ⟨?_,fun {_ _} => hs _ _,?_⟩
    · intro s
      simpa using h _ (.refl s)
    · intro s t u
      simpa using h _ (.trans s t u)
  · intro k f u v he
    by_contra hf
    exact h _ (.func f u v) (by simp only [fitsNeg, fitsPointwise]; exact ⟨hf,he⟩)
  · intro k r u v he
    exact ⟨hr r u v he, hr r v u (fun i => hs _ _ (he i))⟩
  · intro n w
    simpa using h _ (.bot w)
  · intro n w s t
    have a := h _ (.eq w s t true)
    have b := h _ (.eq w s t false)
    simp at a b
    tauto
  · intro n k w r ts
    have a := h _ (.atom w r ts true)
    have b := h _ (.atom w r ts false)
    simp at a b
    tauto
  · intro n w p q
    have a := h _ (.mp w p q)
    have b := h _ (.impLeft w p q)
    have c := h _ (.impRight w p q)
    simp at a b c
    tauto
  · intro n w p t
    simpa using h _ (.all w p t)

end Ground
