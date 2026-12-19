import Mathlib.ModelTheory.Satisfiability
import Mathlib.Tactic

/-!
# Finite refutations and countable saturation

A branch consists of signed assertions, with `true` meaning asserted.
`bad` supplies the finite initial sequents of the calculus, and `inst`
gives the potential witness instances for each universal assertion.
-/
namespace Tableau

def Fits {A : Type} (P : A → Prop) (Γ : List (Bool × A)) : Prop :=
  ∀ q ∈ Γ, q.1 = true ↔ P q.2

/-- Finite proof trees. The witness rule introduces a fresh parameter. -/
inductive Refute {A : Type} (bad : List (Bool × A) → Prop) (supp : A → Finset ℕ)
    (inst : A → Option (ℕ → A)) : List (Bool × A) → Prop where
  | clash {Γ Δ} (hbad : bad Δ) (sub : Δ ⊆ Γ) : Refute bad supp inst Γ
  | opposite {Γ a} (pos : (true, a) ∈ Γ) (neg : (false, a) ∈ Γ) : Refute bad supp inst Γ
  | cut {Γ} (a : A) (pos : Refute bad supp inst ((true, a) :: Γ))
      (neg : Refute bad supp inst ((false, a) :: Γ)) : Refute bad supp inst Γ
  | witness {Γ a f} (neg : (false, a) ∈ Γ) (hi : inst a = some f)
      (i : ℕ) (fresh : ∀ q ∈ Γ, i ∉ supp q.2)
      (next : Refute bad supp inst ((false, f i) :: Γ)) : Refute bad supp inst Γ

/-- Every refutation tree rules out all valuations fitting its branch. -/
theorem sound {A M : Type} [Nonempty M] {bad : List (Bool × A) → Prop}
    {supp : A → Finset ℕ} {inst : A → Option (ℕ → A)}
    (P : (ℕ → M) → A → Prop)
    (avoid : ∀ v Γ, bad Γ → ¬ Fits (P v) Γ)
    (locality : ∀ v w a, (∀ i ∈ supp a, v i = w i) → (P v a ↔ P w a))
    (witness : ∀ v a f, inst a = some f → ¬ P v a → ∀ i, i ∉ supp a →
      ∃ x, ¬ P (Function.update v i x) (f i)) : ¬ Refute bad supp inst [] := by
  have rules {Γ} (h : Refute bad supp inst Γ) : ∀ v, ¬ Fits (P v) Γ := by
    induction h with
    | clash hbad sub =>
      intro v hv
      exact avoid v _ hbad (fun q hq => hv q (sub hq))
    | opposite pos neg =>
      intro v hv
      exact Bool.false_ne_true ((hv _ neg).2 ((hv _ pos).1 rfl))
    | cut a _ _ ihp ihn =>
      intro v hv
      by_cases ha : P v a
      · apply ihp v
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact iff_of_true rfl ha
        · exact hv q hq
      · apply ihn v
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact iff_of_false Bool.false_ne_true ha
        · exact hv q hq
    | @witness Γ a f neg hi i fresh _ ih =>
      intro v hv
      have ha : ¬ P v a := fun h => Bool.false_ne_true ((hv _ neg).2 h)
      obtain ⟨x,hx⟩ := witness v a f hi ha i (fresh _ neg)
      apply ih (Function.update v i x)
      intro q hq
      rcases List.mem_cons.mp hq with rfl | hq
      · exact iff_of_false Bool.false_ne_true hx
      · refine (hv q hq).trans (locality _ _ _ ?_)
        intro j hj
        have hji : j ≠ i := fun h => fresh q hq (h ▸ hj)
        exact (Function.update_of_ne hji x v).symm
  intro h
  exact rules h (fun _ => Classical.choice inferInstance) (by intro q hq; cases hq)

private def Decided {A : Type} (inst : A → Option (ℕ → A)) (a : A)
    (Γ : List (Bool × A)) : Prop :=
  (true, a) ∈ Γ ∨ ((false, a) ∈ Γ ∧
    ∀ f, inst a = some f → ∃ i, (false, f i) ∈ Γ)

/-- Consistent branches can decide one more assertion and provide a witness
for a rejected universal assertion at the same step. -/
private theorem advance {A : Type} {bad : List (Bool × A) → Prop}
    {supp : A → Finset ℕ} {inst : A → Option (ℕ → A)}
    (a : A) (Γ : {Δ // ¬ Refute bad supp inst Δ}) :
    ∃ Δ : {Δ // ¬ Refute bad supp inst Δ}, Γ.val ⊆ Δ.val ∧ Decided inst a Δ.val := by
  classical
  by_cases hp : Refute bad supp inst ((true, a) :: Γ.val)
  · let L := (false, a) :: Γ.val
    have hn : ¬ Refute bad supp inst L := fun h => Γ.property (.cut a hp h)
    have hL : Γ.val ⊆ L := by intro q hq; exact List.mem_cons_of_mem _ hq
    have ha : (false, a) ∈ L := List.mem_cons_self
    cases hi : inst a with
    | none =>
      refine ⟨⟨L,hn⟩,hL,Or.inr ⟨ha,?_⟩⟩
      intro f hf
      rw [hi] at hf
      cases hf
    | some f =>
      obtain ⟨i,hi'⟩ := (L.toFinset.biUnion fun q => supp q.2).exists_notMem
      have fresh : ∀ q ∈ L, i ∉ supp q.2 := by
        intro q hq hit
        exact hi' (Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr hq,hit⟩)
      have hw : ¬ Refute bad supp inst ((false, f i) :: L) :=
        fun h => hn (.witness ha hi i fresh h)
      refine ⟨⟨_,hw⟩,?_,Or.inr ⟨List.mem_cons_of_mem _ ha,?_⟩⟩
      · intro q hq
        exact List.mem_cons_of_mem _ (hL hq)
      · intro g hg
        have : f = g := Option.some.inj (hi.symm.trans hg)
        subst g
        exact ⟨i,List.mem_cons_self⟩
  · refine ⟨⟨_,hp⟩,?_,Or.inl List.mem_cons_self⟩
    intro q hq
    exact List.mem_cons_of_mem _ hq

/-- Every finite part of the union of a growing chain occurs at one stage. -/
private theorem gather {B : Type} (L : ℕ → List B)
    (mono : ∀ {n m}, n ≤ m → L n ⊆ L m) (Γ : List B)
    (each : ∀ q ∈ Γ, ∃ n, q ∈ L n) : ∃ n, Γ ⊆ L n := by
  induction Γ with
  | nil => exact ⟨0,by intro q h; cases h⟩
  | cons q Γ ih =>
    obtain ⟨i,hi⟩ := each q List.mem_cons_self
    obtain ⟨j,hj⟩ := ih (fun r hr => each r (List.mem_cons_of_mem _ hr))
    refine ⟨max i j,?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact mono (le_max_left i j) hi
    · exact mono (le_max_right i j) (hj hr)

/-- A countable consistent system admits a total truth assignment avoiding
all forbidden finite configurations and containing all required witnesses. -/
theorem saturate {A : Type} [Countable A] [Nonempty A]
    {bad : List (Bool × A) → Prop} {supp : A → Finset ℕ}
    {inst : A → Option (ℕ → A)} (h : ¬ Refute bad supp inst []) :
    ∃ P : A → Prop, (∀ Γ, bad Γ → ¬ Fits P Γ) ∧
      ∀ a f, inst a = some f → ¬ P a → ∃ i, ¬ P (f i) := by
  classical
  obtain ⟨enum,onto⟩ := countable_iff_exists_surjective.mp (inferInstance : Countable A)
  let C := {Γ // ¬ Refute bad supp inst Γ}
  have next : ∀ a (Γ : C), ∃ Δ : C, Γ.val ⊆ Δ.val ∧ Decided inst a Δ.val :=
    fun a Γ => advance a Γ
  choose add hadd using next
  let chain : ℕ → C := Nat.rec (motive := fun _ => C) ⟨[],h⟩
    (fun n Γ => add (enum n) Γ)
  let L := fun n => (chain n).val
  have step (n) : L n ⊆ L (n+1) ∧ Decided inst (enum n) (L (n+1)) :=
    hadd (enum n) (chain n)
  have mono {n m} (hnm : n ≤ m) : L n ⊆ L m := by
    induction hnm with
    | refl => intro q hq; exact hq
    | @step m _ ih => intro q hq; exact (step m).1 (ih hq)
  have decided (a : A) : ∃ n, Decided inst a (L n) := by
    obtain ⟨k,rfl⟩ := onto a
    exact ⟨k+1,(step k).2⟩
  let P := fun a => ∃ n, (true, a) ∈ L n
  have negative {a n} (hn : (false,a) ∈ L n) : ¬ P a := by
    rintro ⟨m,hm⟩
    exact (chain (max n m)).property
      (.opposite (mono (le_max_right n m) hm) (mono (le_max_left n m) hn))
  refine ⟨P,?_,?_⟩
  · intro Γ hbad fit
    have each : ∀ q ∈ Γ, ∃ n, q ∈ L n := by
      rintro ⟨b,a⟩ hq
      have hb : b = true ↔ P a := fit _ hq
      cases b with
      | true => exact hb.mp rfl
      | false =>
        obtain ⟨n,hpos | ⟨hneg,_⟩⟩ := decided a
        · exact (Bool.false_ne_true (hb.mpr ⟨n,hpos⟩)).elim
        · exact ⟨n,hneg⟩
    obtain ⟨n,sub⟩ := gather L mono Γ each
    exact (chain n).property (.clash hbad sub)
  · intro a f hi ha
    obtain ⟨n,hpos | ⟨_,hw⟩⟩ := decided a
    · exact (ha ⟨n,hpos⟩).elim
    · obtain ⟨i,hi'⟩ := hw f hi
      exact ⟨i,negative hi'⟩

end Tableau
