import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic

/- Closed formulas are evaluated syntactically at tuples of terms in a supply
of parameters. Atomic equations and relations have separate ground nodes. -/
namespace Ground
open FirstOrder Language

abbrev Terms (L : Language.{0,0}) := L.Term ℕ
abbrev Env (L : Language.{0,0}) (n : ℕ) := Fin n → Terms L
abbrev Form (L : Language.{0,0}) (n : ℕ) := L.BoundedFormula Empty n

inductive Node (L : Language.{0,0}) where
  | eq (s t : Terms L)
  | rel {k : ℕ} (r : L.Relations k) (ts : Env L k)
  | holds {n : ℕ} (φ : Form L n) (w : Env L n)

variable {L : Language.{0,0}} {n k : ℕ}
def entry (s : L.Sentence) : Node L := .holds s Fin.elim0
def plug (w : Env L n) (t : L.Term (Empty ⊕ Fin n)) : Terms L :=
  t.subst (Sum.elim Empty.elim w)

def inst : Node L → Option (ℕ → Node L)
  | .holds (.all φ) w => some (fun i => .holds φ (Fin.snoc w (.var i)))
  | _ => none

structure Laws (T : L.Theory) (P : Node L → Prop) : Prop where
  theory : ∀ s ∈ T, P (entry s)
  eqv : Equivalence (fun s t => P (.eq s t))
  func : ∀ {k} (f : L.Functions k) (u v : Env L k),
    (∀ i, P (.eq (u i) (v i))) → P (.eq (.func f u) (.func f v))
  rel : ∀ {k} (r : L.Relations k) (u v : Env L k),
    (∀ i, P (.eq (u i) (v i))) → (P (.rel r u) ↔ P (.rel r v))
  bot : ∀ {n} (w : Env L n), ¬ P (.holds .falsum w)
  eq : ∀ {n} (w : Env L n) (s t : L.Term (Empty ⊕ Fin n)),
    P (.holds (.equal s t) w) ↔ P (.eq (plug w s) (plug w t))
  atom : ∀ {n k} (w : Env L n) (r : L.Relations k) (ts : Fin k → L.Term (Empty ⊕ Fin n)),
    P (.holds (.rel r ts) w) ↔ P (.rel r (fun i => plug w (ts i)))
  imp : ∀ {n} (w : Env L n) (p q : Form L n),
    P (.holds (.imp p q) w) ↔ (P (.holds p w) → P (.holds q w))
  all : ∀ {n} (w : Env L n) (p : Form L (n+1)) (t : Terms L),
    P (.holds (.all p) w) → P (.holds p (Fin.snoc w t))

end Ground
