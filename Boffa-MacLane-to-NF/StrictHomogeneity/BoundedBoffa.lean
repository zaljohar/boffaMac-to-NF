import StrictHomogeneity.WeakBoffa

namespace StrictHomogeneity.BoundedBoffa
open DefinableMaps CoherentTagged
variable {M : Type} {E : M → M → Prop}

/-- Syntactic bounded formulas: the bound cannot contain the bound variable. -/
inductive Delta0 {C : Type} : {n : ℕ} → Fml C n → Prop
  | bot {n} : Delta0 (.bot : Fml C n)
  | equal {n} (a b : Atom C n) : Delta0 (.equal a b)
  | mem {n} (a b : Atom C n) : Delta0 (.mem a b)
  | imp {n} {p q : Fml C n} : Delta0 p → Delta0 q → Delta0 (.imp p q)
  | ball {n} (a : Atom C n) {p : Fml C (n+1)} : Delta0 p →
      Delta0 (.all (.imp (.mem (.var (Fin.last n)) (a.rename Fin.castSucc)) p))

theorem Delta0.neg {C} {n} {p : Fml C n} (h : Delta0 p) : Delta0 p.neg := .imp h .bot
theorem Delta0.conj {C} {n} {p q : Fml C n} (h : Delta0 p) (g : Delta0 q) : Delta0 (p.conj q) :=
  (Delta0.imp h g.neg).neg

theorem Delta0.rename {C} {n} {p : Fml C n} (h : Delta0 p) {m} (s : Fin n → Fin m) :
    Delta0 (p.rename s) := by
  induction h generalizing m with
  | bot => exact .bot
  | equal => exact .equal _ _
  | mem => exact .mem _ _
  | imp _ _ ih ig => exact .imp (ih s) (ig s)
  | ball a h ih =>
    simp only [Fml.rename, Atom.rename, extend_last]
    have ha : (a.rename Fin.castSucc).rename (extend s) = (a.rename s).rename Fin.castSucc := by
      cases a <;> simp [Atom.rename]
    change Delta0 (.all (.imp (.mem (.var (Fin.last m)) ((a.rename Fin.castSucc).rename (extend s))) _))
    rw [ha]
    exact .ball _ (ih (extend s))

theorem Delta0.subst {n} {p : Fml M n} (h : Delta0 p) {m} (s : Fin n → Atom M m) :
    Delta0 (substFml p s) := by
  induction h generalizing m with
  | bot => exact .bot
  | equal => exact .equal _ _
  | mem => exact .mem _ _
  | imp _ _ ih ig => exact .imp (ih s) (ig s)
  | ball a h ih =>
    simp only [substFml, substAtom]
    have hl : substExtend s (Fin.last _) = .var (Fin.last m) := by simp [substExtend]
    rw [hl]
    have ha : substAtom (substExtend s) (a.rename Fin.castSucc) =
        (substAtom s a).rename Fin.castSucc := by
      cases a <;> simp [substAtom, Atom.rename, substExtend]
    change Delta0 (.all (.imp (.mem (.var (Fin.last m)) (substAtom (substExtend s) (a.rename Fin.castSucc))) _))
    rw [ha]
    exact .ball _ (ih (substExtend s))

theorem Delta0.erase {n} {p : Fml M n} (h : Delta0 p) {m} (s : Fin n → Fin m) (t : M → Fin m) :
    Delta0 (eraseFml p s t) := by
  induction h generalizing m with
  | bot => exact .bot
  | equal => exact .equal _ _
  | mem => exact .mem _ _
  | imp _ _ ih ig => exact .imp (ih s t) (ig s t)
  | ball a h ih =>
    simp only [eraseFml, eraseAtom, extend_last]
    have ha : eraseAtom (extend s) (fun c => (t c).castSucc) (a.rename Fin.castSucc) =
        (eraseAtom s t a).rename Fin.castSucc := by
      cases a <;> simp [eraseAtom, Atom.rename]
    change Delta0 (.all (.imp (.mem (.var (Fin.last m)) (eraseAtom (extend s) (fun c => (t c).castSucc) (a.rename Fin.castSucc))) _))
    rw [ha]
    exact .ball _ (ih (extend s) (fun c => (t c).castSucc))

def BoundedSeparation (E : M → M → Prop) : Prop :=
  ∀ n (φ : Fml Empty (n+1)), Delta0 φ → ∀ a (v : Fin n → M),
    ∃ b, ∀ x, E x b ↔ E x a ∧ φ.eval E Empty.elim (Fin.snoc v x)

def BDef (E : M → M → Prop) {n} (P : (Fin n → M) → Prop) : Prop :=
  ∃ φ : Fml M n, Delta0 φ ∧ ∀ v, φ.eval E id v ↔ P v

theorem bdef_congr {n} {P Q : (Fin n → M) → Prop} (h : BDef E P)
    (hh : ∀ v, P v ↔ Q v) : BDef E Q := by
  obtain ⟨φ,dφ,hφ⟩ := h
  exact ⟨φ,dφ, fun v => (hφ v).trans (hh v)⟩

theorem bdef_eq {n} (a b : Atom M n) :
    BDef E (fun v => a.eval id v = b.eval id v) := ⟨.equal a b,.equal _ _, fun _ => Iff.rfl⟩
theorem bdef_mem {n} (a b : Atom M n) :
    BDef E (fun v => E (a.eval id v) (b.eval id v)) := ⟨.mem a b,.mem _ _, fun _ => Iff.rfl⟩

theorem bdef_and {n} {P Q : (Fin n → M) → Prop} (hP : BDef E P) (hQ : BDef E Q) :
    BDef E (fun v => P v ∧ Q v) := by
  obtain ⟨φ,dφ,hφ⟩ := hP
  obtain ⟨ψ,dψ,hψ⟩ := hQ
  exact ⟨φ.conj ψ,dφ.conj dψ, fun v => (Fml.eval_conj ..).trans (and_congr (hφ v) (hψ v))⟩

theorem bdef_not {n} {P : (Fin n → M) → Prop} (hP : BDef E P) :
    BDef E (fun v => ¬ P v) := by
  obtain ⟨φ,dφ,hφ⟩ := hP
  exact ⟨φ.neg,dφ.neg, fun v => not_congr (hφ v)⟩

theorem bdef_or {n} {P Q : (Fin n → M) → Prop} (hP : BDef E P) (hQ : BDef E Q) :
    BDef E (fun v => P v ∨ Q v) := by
  classical
  exact bdef_congr (bdef_not (bdef_and (bdef_not hP) (bdef_not hQ))) (by tauto)

theorem bdef_imp {n} {P Q : (Fin n → M) → Prop} (hP : BDef E P) (hQ : BDef E Q) :
    BDef E (fun v => P v → Q v) := by
  obtain ⟨φ,dφ,hφ⟩ := hP
  obtain ⟨ψ,dψ,hψ⟩ := hQ
  exact ⟨.imp φ ψ,.imp dφ dψ, fun v => imp_congr (hφ v) (hψ v)⟩

theorem bdef_iff {n} {P Q : (Fin n → M) → Prop} (hP : BDef E P) (hQ : BDef E Q) :
    BDef E (fun v => (P v ↔ Q v)) :=
  bdef_congr (bdef_and (bdef_imp hP hQ) (bdef_imp hQ hP)) (by tauto)

theorem bdef_all {n} (a : Atom M n) {P : (Fin (n+1) → M) → Prop} (h : BDef E P) :
    BDef E (fun v => ∀ x, E x (a.eval id v) → P (Fin.snoc v x)) := by
  obtain ⟨φ,dφ,hφ⟩ := h
  refine ⟨.all (.imp (.mem (.var (Fin.last n)) (a.rename Fin.castSucc)) φ), .ball a dφ, ?_⟩
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  cases a <;> simp [Fml.eval, Atom.eval, Atom.rename, hφ]

theorem bdef_ex {n} (a : Atom M n) {P : (Fin (n+1) → M) → Prop} (h : BDef E P) :
    BDef E (fun v => ∃ x, E x (a.eval id v) ∧ P (Fin.snoc v x)) := by
  classical
  exact bdef_congr (bdef_not (bdef_all a (bdef_not h))) (by intro v; push_neg; rfl)

theorem bdef_subst {n m} {P : (Fin n → M) → Prop} (h : BDef E P)
    (s : Fin n → Atom M m) : BDef E (fun v => P (fun i => (s i).eval id v)) := by
  obtain ⟨φ,dφ,hφ⟩ := h
  exact ⟨substFml φ s,dφ.subst s,fun v => (eval_substFml φ s v).trans (hφ _)⟩

def BDefRel (E : M → M → Prop) (R : M → M → Prop) : Prop :=
  BDef E (fun v : Fin 2 → M => R (v 0) (v 1))

theorem bdef_rel_apply {R : M → M → Prop} (h : BDefRel E R) {n} (a b : Atom M n) :
    BDef E (fun v => R (a.eval id v) (b.eval id v)) := by
  simpa using bdef_subst h ![a,b]
theorem eliminate_params [Nonempty M] (φ : Fml M 2) (dφ : Delta0 φ) :
    ∃ (k : ℕ) (ψ : Fml Empty (k+2)) (p : Fin k → M), Delta0 ψ ∧ ∀ x y,
      ψ.eval E Empty.elim (Fin.snoc (Fin.snoc p x) y) ↔ φ.eval E id ![x,y] := by
  classical
  let d : M := Classical.choice inferInstance
  let A : Finset M := insert d (fmlConsts φ)
  let e : {x // x ∈ A} ≃ Fin (Fintype.card {x // x ∈ A}) := Fintype.equivFin _
  let k := Fintype.card {x // x ∈ A}
  let p : Fin k → M := fun i => (e.symm i).val
  let t : M → Fin k := fun c =>
    if hc : c ∈ A then e ⟨c,hc⟩ else e ⟨d,Finset.mem_insert_self _ _⟩
  let s : Fin 2 → Fin (k+2) := ![(Fin.last k).castSucc, Fin.last (k+1)]
  let ψ := eraseFml φ s (fun c => (t c).castSucc.castSucc)
  refine ⟨k,ψ,p,dφ.erase _ _,fun x y => ?_⟩
  have ht (c : M) (hc : c ∈ fmlConsts φ) :
      p (t c) = c := by
    have hA : c ∈ A := Finset.mem_insert_of_mem hc
    simp [p,t,hA]
  have hh := eraseFml_eval (E := E) φ s (fun c => (t c).castSucc.castSucc)
    (Fin.snoc (Fin.snoc p x) y) (fun c hc => by simpa using ht c hc)
  have hv : Fin.snoc (Fin.snoc p x) y ∘ s = ![x,y] := by
    funext i; fin_cases i <;> simp [s]
  exact hh.trans (by rw [hv])

theorem paramSeparation [Nonempty M] (sep : BoundedSeparation E) (φ : Fml M 1) (a : M) (dφ : Delta0 φ) :
    ∃ c, ∀ x, E x c ↔ E x a ∧ φ.eval E id ![x] := by
  let ψ : Fml M 2 := φ.rename (fun _ => 1)
  obtain ⟨k,θ,p,dθ,hθ⟩ := eliminate_params (E := E) ψ (dφ.rename _)
  obtain ⟨c,hc⟩ := sep (k+1) θ dθ a (Fin.snoc p a)
  refine ⟨c,fun x => ?_⟩
  rw [hc x,hθ]
  rw [Fml.eval_rename]
  have hv : ![a,x] ∘ (fun _ : Fin 1 => (1 : Fin 2)) = ![x] := by
    funext i; fin_cases i; rfl
  rw [hv]

structure BInternalBijection (E : M → M → Prop) (a b : M) where
  equiv : {x // E x a} ≃ {x // E x b}
  graph : BDefRel E (fun x y => ∃ hx : E x a, (equiv ⟨x,hx⟩).val = y)

def BInternalBijection.rel {a b : M} (h : BInternalBijection E a b) (x y : M) : Prop :=
  ∃ hx : E x a, (h.equiv ⟨x,hx⟩).val = y

theorem BInternalBijection.rel_left {a b : M} (h : BInternalBijection E a b) {x y : M}
    (hh : h.rel x y) : E x a := hh.1

theorem BInternalBijection.rel_right {a b : M} (h : BInternalBijection E a b) {x y : M}
    (hh : h.rel x y) : E y b := by
  obtain ⟨hx, rfl⟩ := hh
  exact (h.equiv ⟨x,hx⟩).property

noncomputable def BInternalBijection.symm {a b : M} (h : BInternalBijection E a b) :
    BInternalBijection E b a where
  equiv := h.equiv.symm
  graph := by
    apply bdef_congr (bdef_rel_apply h.graph (.var 1) (.var 0))
    intro v
    change h.rel (v 1) (v 0) ↔ ∃ hx : E (v 0) b, (h.equiv.symm ⟨v 0,hx⟩).val = v 1
    constructor
    · rintro ⟨hx,hh⟩
      have hy : E (v 0) b := h.rel_right ⟨hx,hh⟩
      refine ⟨hy, ?_⟩
      have heq : h.equiv ⟨v 1,hx⟩ = ⟨v 0,hy⟩ := Subtype.ext hh
      rw [← heq, Equiv.symm_apply_apply]
    · rintro ⟨hy,hh⟩
      have hx : E (v 1) a := hh ▸ (h.equiv.symm ⟨v 0,hy⟩).property
      refine ⟨hx, ?_⟩
      have heq : h.equiv.symm ⟨v 0,hy⟩ = ⟨v 1,hx⟩ := Subtype.ext hh
      rw [← heq, Equiv.apply_symm_apply]

theorem bdef_pair (hp : HasPairs E) (he : Extensional E) {n : ℕ}
    (a b c : Atom M n) :
    BDef E (fun v => pair hp (a.eval id v) (b.eval id v) = c.eval id v) := by
  apply bdef_congr (bdef_and (bdef_mem a c) (bdef_and (bdef_mem b c)
    (bdef_all c (bdef_or (bdef_eq (.var (Fin.last n)) (a.rename Fin.castSucc))
      (bdef_eq (.var (Fin.last n)) (b.rename Fin.castSucc))))))
  intro v
  have hv (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp only [Atom.eval_rename,hv]
  simp only [show ∀ x : M, (Atom.var (Fin.last n) : Atom M (n+1)).eval id (Fin.snoc v x) = x from fun x => by simp [Atom.eval]]
  change E (a.eval id v) (c.eval id v) ∧ E (b.eval id v) (c.eval id v) ∧
    (∀ x, E x (c.eval id v) → x = a.eval id v ∨ x = b.eval id v) ↔ _
  constructor
  · rintro ⟨ha,hb,hc⟩
    apply he
    intro x
    rw [pair_mem hp]
    exact ⟨fun h => h.elim (fun h => h ▸ ha) (fun h => h ▸ hb),hc x⟩
  · intro h
    rw [← h]
    exact ⟨(pair_mem hp _ _ _).2 (Or.inl rfl),(pair_mem hp _ _ _).2 (Or.inr rfl),
      fun x => (pair_mem hp _ _ x).1⟩

theorem bdef_ordered (hp : HasPairs E) (he : Extensional E) {n : ℕ}
    (a b c : Atom M n) :
    BDef E (fun v => ordered hp (a.eval id v) (b.eval id v) = c.eval id v) := by
  apply bdef_congr (bdef_ex c (bdef_ex (c.rename Fin.castSucc) (bdef_and
    (bdef_pair hp he ((a.rename Fin.castSucc).rename Fin.castSucc)
      ((a.rename Fin.castSucc).rename Fin.castSucc) (.var (Fin.last n).castSucc))
    (bdef_and (bdef_pair hp he ((a.rename Fin.castSucc).rename Fin.castSucc)
      ((b.rename Fin.castSucc).rename Fin.castSucc) (.var (Fin.last (n+1))))
      (bdef_pair hp he (.var (Fin.last n).castSucc) (.var (Fin.last (n+1)))
        ((c.rename Fin.castSucc).rename Fin.castSucc))))))
  intro v
  have hv (x y : M) : Fin.snoc (Fin.snoc v x) y ∘ Fin.castSucc ∘ Fin.castSucc = v := by funext i; simp
  have hv1 (x : M) : Fin.snoc v x ∘ Fin.castSucc = v := by funext i; simp
  simp only [Atom.eval_rename, Function.comp_assoc, hv, hv1]
  simp only [Atom.eval, Fin.snoc_last, Fin.snoc_castSucc]
  change (∃ s, E s (c.eval id v) ∧ ∃ t, E t (c.eval id v) ∧
    pair hp (a.eval id v) (a.eval id v) = s ∧ pair hp (a.eval id v) (b.eval id v) = t ∧
      pair hp s t = c.eval id v) ↔ _
  constructor
  · rintro ⟨s,_,t,_,hs,ht,hc⟩
    rw [← hs,← ht] at hc
    exact hc
  · intro h
    change ordered hp (a.eval id v) (b.eval id v) = c.eval id v at h
    refine ⟨_,?_,_,?_,rfl,rfl,h⟩
    · rw [← h]; exact (pair_mem hp _ _ _).2 (Or.inl rfl)
    · rw [← h]; exact (pair_mem hp _ _ _).2 (Or.inr rfl)

noncomputable def codedToInternal (hp : HasPairs E) (he : Extensional E)
    {a b g : M} (h : CodedBijection hp a b g) : BInternalBijection E a b := by
  classical
  let f : {x // E x a} → {x // E x b} :=
    fun x => ⟨Classical.choose (h.1 x.val x.property).exists,
      (Classical.choose_spec (h.1 x.val x.property).exists).1⟩
  have hf (x : {x // E x a}) : E (ordered hp x.val (f x).val) g :=
    (Classical.choose_spec (h.1 x.val x.property).exists).2
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    obtain ⟨z,hz,hu⟩ := h.2 (f x).val (f x).property
    exact (hu x.val ⟨x.property,hf x⟩).trans
      (hu y.val ⟨y.property,by rw [hxy]; exact hf y⟩).symm
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨x,hx,hu⟩ := h.2 y.val y.property
    refine ⟨⟨x,hx.1⟩, Subtype.ext ?_⟩
    obtain ⟨z,hz,hu⟩ := h.1 x hx.1
    exact (hu _ ⟨(f ⟨x,hx.1⟩).property,hf ⟨x,hx.1⟩⟩).trans (hu y.val ⟨y.property,hx.2⟩).symm
  let e := Equiv.ofBijective f ⟨hi,hs⟩
  refine ⟨e, ?_⟩
  apply bdef_congr (bdef_and (bdef_mem (.var 0) (.constant a))
    (bdef_and (bdef_mem (.var 1) (.constant b))
      (bdef_ex (.constant g) (bdef_ordered hp he (.var 0) (.var 1) (.var 2)))))
  intro v
  change E (v 0) a ∧ E (v 1) b ∧ (∃ z, E z g ∧ ordered hp (v 0) (v 1) = z) ↔
    ∃ hx : E (v 0) a, (f ⟨v 0,hx⟩).val = v 1
  constructor
  · rintro ⟨hx,hy,z,hg,rfl⟩
    obtain ⟨w,hw,hu⟩ := h.1 (v 0) hx
    exact ⟨hx,(hu _ ⟨(f ⟨v 0,hx⟩).property,hf ⟨v 0,hx⟩⟩).trans (hu _ ⟨hy,hg⟩).symm⟩
  · rintro ⟨hx,hh⟩
    exact ⟨hx,hh ▸ (f ⟨v 0,hx⟩).property,
      ⟨_,hh ▸ hf ⟨v 0,hx⟩,rfl⟩⟩

-- All subset images here are taken inside an existing codomain.
theorem image_exists [Nonempty M] (sep : BoundedSeparation E)
    {a b p q : M} (_hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : BInternalBijection E a b) (x : {x // E x p}) :
    ∃ y : {y // E y q}, ∀ z, E z y.val ↔ ∃ u, E u x.val ∧ h.rel u z := by
  have hd : BDef E (fun v : Fin 1 → M => ∃ u, E u x.val ∧ h.rel u (v 0)) := by
    apply bdef_congr (bdef_ex (.constant x.val) (bdef_rel_apply h.graph (.var 1) (.var 0)))
    intro v; rfl
  obtain ⟨φ,dφ,hφ⟩ := hd
  obtain ⟨y,hy0⟩ := paramSeparation sep φ b dφ
  have hy (z : M) : E z y ↔ E z b ∧ ∃ u, E u x.val ∧ h.rel u z :=
    (hy0 z).trans (and_congr_right fun _ => hφ ![z])
  refine ⟨⟨y,(hq _).2 (fun z hz => ((hy z).1 hz).1)⟩,fun z => ?_⟩
  rw [hy]
  exact ⟨And.right,fun ⟨u,hu,hr⟩ => ⟨h.rel_right hr,u,hu,hr⟩⟩

noncomputable def powerMap [Nonempty M] (sep : BoundedSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : BInternalBijection E a b) (x : {x // E x p}) : {y // E y q} :=
  Classical.choose (image_exists sep hp hq h x)

theorem powerMap_mem [Nonempty M] (sep : BoundedSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : BInternalBijection E a b) (x : {x // E x p}) (u : {u // E u a}) :
    E (h.equiv u).val (powerMap sep hp hq h x).val ↔ E u.val x.val := by
  rw [show ∀ z, E z (powerMap sep hp hq h x).val ↔ ∃ v, E v x.val ∧ h.rel v z from
    Classical.choose_spec (image_exists sep hp hq h x)]
  constructor
  · rintro ⟨v,hv,hva,he⟩
    have hh := congrArg Subtype.val (h.equiv.injective (Subtype.ext he))
    exact hh ▸ hv
  · intro hu; exact ⟨u.val,hu,u.property,rfl⟩

noncomputable def powerLift [Nonempty M] (he : Extensional E) (sep : BoundedSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : BInternalBijection E a b) : BInternalBijection E p q := by
  let f := powerMap sep hp hq h
  have hf (x : {x // E x p}) (u : {u // E u a}) :
      E (h.equiv u).val (f x).val ↔ E u.val x.val := powerMap_mem sep hp hq h x u
  let g := powerMap sep hq hp h.symm
  have hg (y : {y // E y q}) (u : {u // E u b}) :
      E (h.equiv.symm u).val (g y).val ↔ E u.val y.val :=
    powerMap_mem sep hq hp h.symm y u
  have hfg (y : {y // E y q}) : f (g y) = y := by
    apply Subtype.ext
    apply he
    intro z
    by_cases hz : E z b
    · let u := h.equiv.symm ⟨z,hz⟩
      have hu : (h.equiv u).val = z := congrArg Subtype.val (h.equiv.apply_symm_apply ⟨z,hz⟩)
      simpa only [hu] using (hf (g y) u).trans (hg y ⟨z,hz⟩)
    · exact iff_of_false (fun hh => hz ((hq _).1 (f (g y)).property _ hh))
        (fun hh => hz ((hq _).1 y.property _ hh))
  have hgf (x : {x // E x p}) : g (f x) = x := by
    apply Subtype.ext
    apply he
    intro z
    by_cases hz : E z a
    · let u := h.equiv ⟨z,hz⟩
      have hu : (h.equiv.symm u).val = z := congrArg Subtype.val (h.equiv.symm_apply_apply ⟨z,hz⟩)
      simpa only [hu] using (hg (f x) u).trans (hf x ⟨z,hz⟩)
    · exact iff_of_false (fun hh => hz ((hp _).1 (g (f x)).property _ hh))
        (fun hh => hz ((hp _).1 x.property _ hh))
  refine ⟨⟨f,g,hgf,hfg⟩,?_⟩
  apply bdef_congr (bdef_and (bdef_mem (.var 0) (.constant p))
    (bdef_and (bdef_mem (.var 1) (.constant q))
      (bdef_all (.constant b) (bdef_iff (bdef_mem (.var 2) (.var 1))
        (bdef_ex (.var 0) (bdef_rel_apply h.graph (.var 3) (.var 2)))))))
  intro v
  change E (v 0) p ∧ E (v 1) q ∧ (∀ z, E z b → (E z (v 1) ↔ ∃ u, E u (v 0) ∧ h.rel u z)) ↔
    ∃ hx : E (v 0) p, (f ⟨v 0,hx⟩).val = v 1
  constructor
  · rintro ⟨hx,hy,hh⟩
    refine ⟨hx,he _ _ (fun z => ?_)⟩
    by_cases hz : E z b
    · exact (Classical.choose_spec (image_exists sep hp hq h ⟨v 0,hx⟩) z).trans (hh z hz).symm
    · exact iff_of_false (fun ha => hz ((hq _).1 (f ⟨v 0,hx⟩).property _ ha))
        (fun ha => hz ((hq _).1 hy _ ha))
  · rintro ⟨hx,hh⟩
    exact ⟨hx,hh ▸ (f ⟨v 0,hx⟩).property,fun z _ => hh ▸ Classical.choose_spec (image_exists sep hp hq h ⟨v 0,hx⟩) z⟩

theorem powerLift_mem [Nonempty M] (he : Extensional E) (sep : BoundedSeparation E)
    {a b p q : M} (hp : IsPowerSet E p a) (hq : IsPowerSet E q b)
    (h : BInternalBijection E a b) (x : {x // E x p}) (u : {u // E u a}) :
    E (h.equiv u).val ((powerLift he sep hp hq h).equiv x).val ↔ E u.val x.val :=
  powerMap_mem sep hp hq h x u

theorem auto_power (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    {a p : M} (hp : IsPowerSet E p a) : IsPowerSet E (j p) (j a) := by
  intro z
  obtain ⟨w,rfl⟩ := j.surjective z
  rw [hj,hp]
  constructor
  · intro h x hx
    obtain ⟨y,rfl⟩ := j.surjective x
    exact (hj _ _).2 (h y ((hj _ _).1 hx))
  · intro h x hx
    exact (hj _ _).1 (h (j x) ((hj _ _).2 hx))

noncomputable def tower (hp : HasPowerSets E) (a : M) : ℕ → M
  | 0 => a
  | n+1 => Classical.choose (hp (tower hp a n))

theorem tower_power (hp : HasPowerSets E) (a : M) (n : ℕ) :
    IsPowerSet E (tower hp a (n+1)) (tower hp a n) := Classical.choose_spec (hp _)

structure Ascending (E : M → M → Prop) where
  B : ℕ → M
  power : ∀ n, IsPowerSet E (B (n+1)) (B n)
  step : (n : ℕ) → {x // E x (B n)} ≃ {x // E x (B (n+1))}
  coherent : ∀ n (x : {x // E x (B n)}) (y : {y // E y (B (n+1))}),
    E (step n x).val (step (n+1) y).val ↔ E x.val y.val

noncomputable def lifts [Nonempty M] (he : Extensional E) (sep : BoundedSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (B : ℕ → M) (hp : ∀ n, IsPowerSet E (B (n+1)) (B n))
    (seed : BInternalBijection E (j (B 0)) (B 1)) :
    (n : ℕ) → BInternalBijection E (j (B n)) (B (n+1))
  | 0 => seed
  | n+1 => powerLift he sep (auto_power j hj (hp n)) (hp (n+1)) (lifts he sep j hj B hp seed n)

noncomputable def ascending [Nonempty M] (he : Extensional E) (sep : BoundedSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (B : ℕ → M) (hp : ∀ n, IsPowerSet E (B (n+1)) (B n))
    (seed : BInternalBijection E (j (B 0)) (B 1)) : Ascending E := by
  let L := lifts he sep j hj B hp seed
  refine ⟨B,hp,fun n => (autoElements j hj (B n)).trans (L n).equiv,?_⟩
  intro n x y
  change E ((L n).equiv (autoElements j hj (B n) x)).val
      ((L (n+1)).equiv (autoElements j hj (B (n+1)) y)).val ↔ E x.val y.val
  exact (powerLift_mem he sep (auto_power j hj (hp n)) (hp (n+1)) (L n)
    (autoElements j hj (B (n+1)) y) (autoElements j hj (B n) x)).trans (hj _ _)

namespace Ascending
variable (H : Ascending E)
def Carrier (n : ℕ) := {x // E x (H.B n)}
noncomputable def walk : (n : ℕ) → H.Carrier 0 ≃ H.Carrier n
  | 0 => Equiv.refl _
  | n+1 => (walk n).trans (H.step n)

def collapsed (x y : H.Carrier 0) : Prop := E x.val (H.step 0 y).val

theorem walk_mem (n : ℕ) (x y : H.Carrier 0) :
    E (H.walk n x).val (H.walk (n+1) y).val ↔ H.collapsed x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    exact (H.coherent n (H.walk n x) (H.walk (n+1) y)).trans ih

theorem extensionality (he : Extensional E) : Extensional H.collapsed := by
  intro a b hab
  apply (H.step 0).injective
  apply Subtype.ext
  apply he
  intro z
  by_cases hz : E z (H.B 0)
  · exact hab ⟨z,hz⟩
  · exact iff_of_false (fun h => hz ((H.power 0 _).1 (H.step 0 a).property _ h))
      (fun h => hz ((H.power 0 _).1 (H.step 0 b).property _ h))

-- Nonnegative typed predication: a single lower bound for all binders can
-- be taken by syntactic induction. Only pure membership is used.
theorem predication {n : ℕ} {φ : Fml Empty n} {ρ : Fin n → ℤ}
    (h : Typed none φ ρ) :
    ∃ lower : ℤ, ∀ b : ℤ, lower ≤ b → (∀ i, 0 ≤ ρ i + b) →
      ∃ ψ : Fml M n, Delta0 ψ ∧ ∀ w : Fin n → H.Carrier 0,
        ψ.eval E id (fun i => (H.walk (ρ i+b).toNat (w i)).val) ↔
          φ.eval H.collapsed Empty.elim w := by
  induction φ with
  | bot => exact ⟨0,fun _ _ _ => ⟨.bot,.bot,fun _ => Iff.rfl⟩⟩
  | equal a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ i = ρ j := h
        refine ⟨0,fun b _ _ => ⟨.equal (.var i) (.var j),.equal _ _,fun w => ?_⟩⟩
        simp only [Fml.eval,Atom.eval]
        rw [ht]
        exact ⟨fun h => (H.walk _).injective (Subtype.ext h),fun h => congrArg (fun x => (H.walk (ρ j+b).toNat x).val) h⟩
  | mem a c =>
    cases a with
    | constant c => exact c.elim
    | var i =>
      cases c with
      | constant c => exact c.elim
      | var j =>
        have ht : ρ j = ρ i + 1 := h
        refine ⟨0,fun b _ hb => ⟨.mem (.var i) (.var j),.mem _ _,fun w => ?_⟩⟩
        have ht' : (ρ j+b).toNat = (ρ i+b).toNat+1 := by have := hb i; omega
        simp only [Fml.eval,Atom.eval]
        rw [ht']
        exact H.walk_mem _ _ _
  | imp a c iha ihc =>
    obtain ⟨l,hl⟩ := iha h.1
    obtain ⟨m,hm⟩ := ihc h.2
    refine ⟨max l m,fun b hb hn => ?_⟩
    obtain ⟨p,dp,hp⟩ := hl b (le_trans (le_max_left _ _) hb) hn
    obtain ⟨q,dq,hq⟩ := hm b (le_trans (le_max_right _ _) hb) hn
    exact ⟨.imp p q,.imp dp dq,fun w => imp_congr (hp w) (hq w)⟩
  | @all n φ ih =>
    obtain ⟨t,_,hφ⟩ := h
    obtain ⟨l,hl⟩ := ih hφ
    refine ⟨max l (-t),fun b hb hn => ?_⟩
    have ht : 0 ≤ t+b := by have := le_trans (le_max_right l (-t)) hb; omega
    have hbb : ∀ i, 0 ≤ Fin.snoc (α := fun _ => ℤ) ρ t i + b := by
      intro i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [hn,ht]
    obtain ⟨ψ,dψ,hψ⟩ := hl b (le_trans (le_max_left _ _) hb) hbb
    let k := (t+b).toNat
    refine ⟨.all (.imp (.mem (.var (Fin.last n)) (.constant (H.B k))) ψ),.ball (.constant (H.B k)) dψ,fun w => ?_⟩
    have hw (a : H.Carrier 0) :
        (fun i => (H.walk (Fin.snoc (α := fun _ => ℤ) ρ t i+b).toNat (Fin.snoc (α := fun _ => H.Carrier 0) w a i)).val) =
        Fin.snoc (fun i => (H.walk (ρ i+b).toNat (w i)).val) (H.walk k a).val := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact congrArg (fun t : ℤ => (H.walk (t+b).toNat a).val) (Fin.snoc_last (α := fun _ => ℤ) t ρ)
      · simp only [Fin.snoc_castSucc]
        exact congrArg (fun t : ℤ => (H.walk (t+b).toNat (w j)).val) (Fin.snoc_castSucc (α := fun _ => ℤ) t ρ j)
    simp only [Fml.eval,Atom.eval,Fin.snoc_last,id_eq]
    constructor
    · intro hh a
      apply (hψ (Fin.snoc w a)).1
      rw [hw]
      exact hh _ (H.walk k a).property
    · intro hh x hx
      obtain ⟨a,ha⟩ := (H.walk k).surjective ⟨x,hx⟩
      have hh' := (hψ (Fin.snoc w a)).2 (hh a)
      rw [hw,ha] at hh'
      exact hh'

theorem comprehension [Nonempty M] (sep : BoundedSeparation E)
    (n : ℕ) (φ : Fml Empty (n+1)) (h : ∃ ρ, Typed none φ ρ)
    (w : Fin n → H.Carrier 0) :
    ∃ a : H.Carrier 0, ∀ x, H.collapsed x a ↔ φ.eval H.collapsed Empty.elim (Fin.snoc w x) := by
  obtain ⟨ρ,hρ⟩ := h
  obtain ⟨c,hc⟩ := H.predication hρ
  let b := max c (∑ i : Fin (n+1), |ρ i|)
  have hb (i : Fin (n+1)) : 0 ≤ ρ i+b := by
    have hsum : |ρ i| ≤ ∑ j : Fin (n+1), |ρ j| :=
      Finset.single_le_sum (f := fun j : Fin (n+1) => |ρ j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have hab := neg_le_abs (ρ i)
    have hh : (∑ i : Fin (n+1), |ρ i|) ≤ b := le_max_right _ _
    omega
  obtain ⟨ψ,dψ,hψ⟩ := hc b (le_max_left _ _) hb
  let k := (ρ (Fin.last n)+b).toNat
  let s : Fin (n+1) → Atom M 1 := Fin.lastCases (.var 0)
    (fun i => .constant (H.walk (ρ i.castSucc+b).toNat (w i)).val)
  obtain ⟨a,ha⟩ := paramSeparation sep (substFml ψ s) (H.B k) (dψ.subst s)
  have hka : E a (H.B (k+1)) := (H.power k a).2 (fun x hx => (ha x).1 hx |>.1)
  let u := (H.walk (k+1)).symm ⟨a,hka⟩
  have hu : (H.walk (k+1) u).val = a := congrArg Subtype.val ((H.walk (k+1)).apply_symm_apply ⟨a,hka⟩)
  refine ⟨u,fun x => ?_⟩
  have hmem := H.walk_mem k x u
  rw [hu,ha] at hmem
  have heval := eval_substFml (E := E) ψ s ![(H.walk k x).val]
  have hvals : (fun i => (s i).eval id ![(H.walk k x).val]) =
      (fun i => (H.walk (ρ i+b).toNat (Fin.snoc (α := fun _ => H.Carrier 0) w x i)).val) := by
    funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [s,Atom.eval,k]
  rw [hvals] at heval
  exact hmem.symm.trans (⟨fun h => (heval.trans (hψ _)).1 h.2,
    fun h => ⟨(H.walk k x).property,(heval.trans (hψ _)).2 h⟩⟩)

end Ascending

/-- Scott shift suffices, without rank existence or either replacement schema.
The rank comparison is the one in the assumed shift, not a new axiom. -/
theorem NF_from_shift [Nonempty M] (he : Extensional E) (hp : HasPowerSets E)
    (hpair : HasPairs E) (sep : BoundedSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (lowerRank : M → M → Prop) (shift : ScottShift hpair lowerRank j) :
    ∃ H : Ascending E, NFModel H.collapsed := by
  obtain ⟨κ,a,p,ha,hκ,hp',hjκ⟩ := shift
  obtain ⟨g,hg⟩ := ((hjκ.2 (j a)).1 ((hj _ _).2 ha)).1
  let B : ℕ → M := fun n => match n with
    | 0 => a
    | n+1 => tower hp p n
  have hB (n : ℕ) : IsPowerSet E (B (n+1)) (B n) := by
    cases n with
    | zero => exact hp'
    | succ n => exact tower_power hp p n
  let seed : BInternalBijection E (j (B 0)) (B 1) := codedToInternal hpair he hg
  let H := ascending he sep j hj B hB seed
  have hn : Nonempty (H.Carrier 0) := by
    have ht : E (H.B 0) (H.B 1) := (H.power 0 _).2 (fun x hx => hx)
    exact ⟨(H.step 0).symm ⟨H.B 0,ht⟩⟩
  exact ⟨H,⟨hn,H.extensionality he,H.comprehension sep⟩⟩


open FirstOrder Language ExactFO
open ExactFO.Source

def Core (S : Set (Fml Empty 0)) : Prop :=
  extensionalitySentence ∈ S ∧ pairingSentence ∈ S ∧ powerSetSentence ∈ S ∧
  ∀ n (φ : Fml Empty (n+1)), Delta0 φ → separationSentence φ ∈ S

theorem boundedSeparation_of_axioms (S : Set (Fml Empty 0))
    (hsep : ∀ n (φ : Fml Empty (n+1)), Delta0 φ → separationSentence φ ∈ S)
    (hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) : BoundedSeparation E := by
  intro n φ dφ a v
  have h := (eval_closeAll (E := E) (separationOpen φ)).1
    (hS _ (hsep n φ dφ)) (Fin.snoc v a)
  exact (eval_separationOpen φ v a).1 h
theorem from_boffa_over (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hcore : Core S) (h : (WeakBoffa.BoffaOver S cmp).IsSatisfiable) :
    ∃ (M : Type) (_ : Nonempty M) (E : M → M → Prop),
      (∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0) ∧
      ∃ H : Ascending E, NFModel H.collapsed := by
  obtain ⟨M⟩ := h
  let E := rel (C := Empty) M
  have hr {φ : (lang Empty).Sentence} (ha : φ ∈ WeakBoffa.BoffaOver S cmp) : M ⊨ φ :=
    Theory.realize_sentence_of_mem (WeakBoffa.BoffaOver S cmp) ha
  have hS : ∀ φ ∈ S, φ.eval E Empty.elim Fin.elim0 := by
    intro φ hφ
    exact (eval_pure φ).1 (hr (Or.inl ⟨φ,hφ,rfl⟩))
  have he : Extensional E := by
    simpa [extensionalitySentence,Fml.eval,Atom.eval,Fin.snoc,Extensional] using hS _ hcore.1
  let hp := (eval_pairingSentence (E := E)).1 (hS _ hcore.2.1)
  let j : M ≃ M := Equiv.ofBijective (shift (C := Empty) M)
    ((eval_bijectiveAx).1 (hr (Or.inr (by simp))))
  have hj : ∀ x y, E (j x) (j y) ↔ E x y :=
    fun x y => ((eval_automorphismAx).1 (hr (Or.inr (by simp))) x y).symm
  have hc := hr (Or.inr (by simp : cardinalAx cmp ∈ ({bijectiveAx,automorphismAx,cardinalAx cmp} : Set (lang Empty).Sentence)))
  rw [ExactFO.sentence_eval] at hc
  simp only [cardinalAx,sat_ex,sat_inf,sat_mem,sat_scottFO hp he,sat_powerFO,val_v,val_f] at hc
  have hsc : ScottShift hp (fun x y => cmp.eval E Empty.elim ![x,y]) j := by
    simpa [ScottShift,E,j,Fin.snoc] using hc
  obtain ⟨H,hH⟩ := NF_from_shift he ((eval_powerSetSentence E).1 (hS _ hcore.2.2.1))
    hp (boundedSeparation_of_axioms S hcore.2.2.2 hS) j hj _ hsc
  exact ⟨M,inferInstance,E,hS,H,hH⟩


/-- Full NF from the unchanged Boffa axioms over bounded Separation. -/
theorem BoffaOver_to_NF (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hcore : Core S) (h : (WeakBoffa.BoffaOver S cmp).IsSatisfiable) :
    WeakBoffa.NFTheory.IsSatisfiable := by
  obtain ⟨M,hM,E,_,H,hH⟩ := from_boffa_over S cmp hcore h
  exact WeakBoffa.nf_satisfiable hH

/-- Minimal pure fragment sufficient for the model transfer. The Scott
comparison is supplied by the unchanged shift sentence, not by this fragment. -/
def MinimalPure : Set (Fml Empty 0) :=
  {σ | σ = extensionalitySentence ∨ σ = pairingSentence ∨ σ = powerSetSentence ∨
    ∃ (n : ℕ) (φ : Fml Empty (n+1)), Delta0 φ ∧ σ = separationSentence φ}

theorem minimalCore : Core MinimalPure := by
  refine ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)), ?_⟩
  intro n φ dφ
  exact Or.inr (Or.inr (Or.inr ⟨n,φ,dφ,rfl⟩))

theorem MinimalBoffa_to_NF (cmp : Fml Empty 2)
    (h : (WeakBoffa.BoffaOver MinimalPure cmp).IsSatisfiable) :
    WeakBoffa.NFTheory.IsSatisfiable := BoffaOver_to_NF _ cmp minimalCore h

end StrictHomogeneity.BoundedBoffa
#print axioms StrictHomogeneity.BoundedBoffa.NF_from_shift
#print axioms StrictHomogeneity.BoundedBoffa.BoffaOver_to_NF

#print axioms StrictHomogeneity.BoundedBoffa.MinimalBoffa_to_NF
