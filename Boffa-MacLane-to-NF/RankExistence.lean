import MacLane

/-!
# Least stages in the concrete Mac Lane base

The Rank axiom only supplies an upper bound. To obtain the least stage,
first show that any two internal subhierarchies agree on an initial segment
exhausting at least one of them. All selections of a least element take
place on a set obtained by the model's bounded Separation. In particular,
external well-foundedness is never required.
-/

namespace StrictHomogeneity.MacLane
open BoundedBoffa
variable {M : Type} {E : M → M → Prop} {H K A a b x y z : M}

private theorem inc_trans (h : Included E x y) (g : Included E y z) :
    Included E x z := fun u hu => g u (h u hu)

private theorem inc_antisymm (h : BaseProperties E) (f : Included E x y)
    (g : Included E y x) : x = y := h.ext _ _ (fun u => ⟨f u, g u⟩)

private theorem below_of_not_inc (hH : Subhierarchy E H) (ha : E a H) (hb : E b H)
    (hne : ¬ Included E a b) : Proper E b a :=
  ⟨hH.2.1 a ha b hb hne, hne⟩

private theorem bdef_inc {n : ℕ} (s t : Atom M n) :
    BDef E (fun v => Included E (s.eval id v) (t.eval id v)) := by
  apply bdef_congr (bdef_all s (bdef_mem (.var (Fin.last n)) (t.rename Fin.castSucc)))
  intro v
  have h (u : M) : Fin.snoc v u ∘ Fin.castSucc = v := by funext i; simp
  simp only [Atom.eval_rename, h, Included]
  simp [Atom.eval]

private theorem bdef_prop {n : ℕ} (s t : Atom M n) :
    BDef E (fun v => Proper E (s.eval id v) (t.eval id v)) :=
  bdef_and (bdef_inc s t) (bdef_not (bdef_inc t s))

private theorem separate (h : BaseProperties E) (H : M) (P : M → Prop)
    (hd : BDef E (fun v : Fin 1 → M => P (v 0))) :
    ∃ A, ∀ z, E z A ↔ E z H ∧ P z := by
  have : Nonempty M := ⟨H⟩
  obtain ⟨φ, dφ, hφ⟩ := hd
  obtain ⟨A, hA⟩ := paramSeparation h.separation φ H dφ
  exact ⟨A, fun z => (hA z).trans (and_congr_right fun _ => hφ ![z])⟩

private theorem least (h : BaseProperties E) (hH : Subhierarchy E H) (P : M → Prop)
    (hd : BDef E (fun v : Fin 1 → M => P (v 0))) (hne : ∃ z, E z H ∧ P z) :
    ∃ a, E a H ∧ P a ∧ ∀ z, E z H → P z → Included E a z := by
  obtain ⟨A, hA⟩ := separate h H P hd
  obtain ⟨z, hz⟩ := hne
  obtain ⟨a, ha, hl⟩ := hH.2.2.1 A (fun u hu => ((hA u).mp hu).1)
    ⟨z, (hA z).mpr hz⟩
  exact ⟨a, ((hA a).mp ha).1, ((hA a).mp ha).2,
    fun u hu hpu => hl u ((hA u).mpr ⟨hu, hpu⟩)⟩

/-- An agreement at a stage means that the stage belongs to both families
and that their strict predecessors of the stage coincide. -/
def Agrees (E : M → M → Prop) (H K a : M) : Prop :=
  E a H ∧ E a K ∧
    (∀ z, E z H → Proper E z a → E z K) ∧
    (∀ z, E z K → Proper E z a → E z H)

private theorem agrees_symm (h : Agrees E H K a) : Agrees E K H a :=
  ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩

private theorem bdef_prior (H K : M) : BDef E (fun v : Fin 1 → M =>
    ∀ z, E z H → Proper E z (v 0) → E z K) := by
  apply bdef_congr (bdef_all (.constant H)
    (bdef_imp (bdef_prop (.var 1) (.var 0)) (bdef_mem (.var 1) (.constant K))))
  intro v
  rfl

private theorem bdef_agrees (H K : M) :
    BDef E (fun v : Fin 1 → M => Agrees E H K (v 0)) :=
  bdef_and (bdef_mem (.var 0) (.constant H))
    (bdef_and (bdef_mem (.var 0) (.constant K))
      (bdef_and (bdef_prior H K) (bdef_prior K H)))

private def FirstDisagreement (E : M → M → Prop) (H K a : M) : Prop :=
  E a H ∧ ¬ Agrees E H K a ∧ ∀ z, E z H → Proper E z a → Agrees E H K z

private theorem first (h : BaseProperties E) (hH : Subhierarchy E H)
    (hne : ¬ ∀ z, E z H → Agrees E H K z) :
    ∃ a, FirstDisagreement E H K a := by
  have hx : ∃ z, E z H ∧ ¬ Agrees E H K z := by
    by_contra! hn
    exact hne hn
  obtain ⟨a, ha, hna, hl⟩ := least h hH (fun z => ¬ Agrees E H K z)
    (bdef_not (bdef_agrees H K)) hx
  refine ⟨a, ha, hna, fun z hz hza => ?_⟩
  by_contra hn
  exact hza.2 (hl z hz hn)

private theorem earlier (h : BaseProperties E) (hK : Subhierarchy E K)
    (ha : FirstDisagreement E H K a) (hb : FirstDisagreement E K H b)
    (hx : E x H) (hxa : Proper E x a) : E x K ∧ Proper E x b := by
  have hg := ha.2.2 x hx hxa
  have hxK := hg.2.1
  refine ⟨hxK, ?_⟩
  have hnbx : ¬ Included E b x := by
    intro hbx
    have hnxb : ¬ Included E x b := by
      intro hxb
      have he := inc_antisymm h hxb hbx
      exact hb.2.1 (he ▸ agrees_symm hg)
    have hbH := hg.2.2.2 b hb.1 ⟨hbx, hnxb⟩
    have hba : Proper E b a :=
      ⟨inc_trans hbx hxa.1, fun hab => hxa.2 (inc_trans hab hbx)⟩
    exact hb.2.1 (agrees_symm (ha.2.2 b hbH hba))
  exact below_of_not_inc hK hb.1 hxK hnbx

/- A stage is determined by its predecessors. With a greatest predecessor it
is the powerset of that predecessor. Otherwise it is their union, including
the case of no predecessors. -/
private theorem limit_case (h : BaseProperties E) (hH : Subhierarchy E H)
    (hA : ∀ z, E z A ↔ E z H ∧ Proper E z a) (hlim : NoGreatest E A) :
    UnionGraph E a A := by
  obtain ⟨u, hu, hU⟩ := hH.2.2.2.2 A (fun z hz => ((hA z).mp hz).1) hlim
  have hua : Included E u a := by
    intro y hy
    obtain ⟨z, hz, hyz⟩ := (hU y).mp hy
    exact ((hA z).mp hz).2.1 y hyz
  have hau : Included E a u := by
    by_contra hn
    obtain ⟨z, hz, huz⟩ := hlim u ((hA u).mpr ⟨hu, hua, hn⟩)
    exact huz.2 (fun y hy => (hU y).mpr ⟨z,hz,hy⟩)
  exact inc_antisymm h hua hau ▸ hU

private theorem successor_case (hH : Subhierarchy E H) (ha : E a H)
    (hA : ∀ z, E z A ↔ E z H ∧ Proper E z a)
    (hx : E x A) (hm : ∀ z, E z A → ¬ Proper E x z) : IsPowerSet E a x := by
  obtain ⟨hxH, hxa⟩ := (hA x).mp hx
  apply hH.2.2.2.1 x hxH a ha
  refine ⟨hxa, fun z hz hxz => ?_⟩
  by_contra hn
  exact hm z ((hA z).mpr ⟨hz, below_of_not_inc hH ha hz hn⟩) hxz

private theorem determined (h : BaseProperties E) (hH : Subhierarchy E H)
    (hK : Subhierarchy E K) (ha : E a H) (hb : E b K)
    (hA : ∀ z, E z A ↔ E z H ∧ Proper E z a)
    (hB : ∀ z, E z A ↔ E z K ∧ Proper E z b) : a = b := by
  by_cases hlim : NoGreatest E A
  · have ha' := limit_case h hH hA hlim
    have hb' := limit_case h hK hB hlim
    exact h.ext _ _ (fun z => (ha' z).trans (hb' z).symm)
  · unfold NoGreatest at hlim
    push Not at hlim
    obtain ⟨x, hx, hm⟩ := hlim
    have ha' := successor_case hH ha hA hx hm
    have hb' := successor_case hK hb hB hx hm
    exact h.ext _ _ (fun z => (ha' z).trans (hb' z).symm)

/-- One subhierarchy agrees with the other at every one of its stages. -/
theorem compare_hierarchies (h : BaseProperties E) (hH : Subhierarchy E H)
    (hK : Subhierarchy E K) :
    (∀ a, E a H → Agrees E H K a) ∨ (∀ b, E b K → Agrees E K H b) := by
  by_contra hn
  obtain ⟨a,ha⟩ := first h hH (fun g => hn (.inl g))
  obtain ⟨b,hb⟩ := first h hK (fun g => hn (.inr g))
  obtain ⟨A,hA⟩ := separate h H (fun z => Proper E z a)
    (bdef_prop (.var 0) (.constant a))
  have hAB (z : M) : (E z H ∧ Proper E z a) ↔ (E z K ∧ Proper E z b) :=
    ⟨fun hz => earlier h hK ha hb hz.1 hz.2, fun hz => earlier h hH hb ha hz.1 hz.2⟩
  have heq : a = b := determined h hH hK ha.1 hb.1 hA (fun z => (hA z).trans (hAB z))
  subst b
  exact ha.2.1 ⟨ha.1,hb.1,fun z hz hp => ((hAB z).mp ⟨hz,hp⟩).1,
    fun z hz hp => ((hAB z).mpr ⟨hz,hp⟩).1⟩

/-- A stage strictly earlier than a member of H already belongs to H. -/
theorem earlier_stage (h : BaseProperties E) (hH : Subhierarchy E H) (ha : E a H)
    (hb : Stage E b) (hn : ¬ Included E a b) : E b H ∧ Proper E b a := by
  obtain ⟨K,hK,hbK⟩ := hb
  rcases compare_hierarchies h hH hK with allH | allK
  · have hag := allH a ha
    have hba := below_of_not_inc hK hag.2.1 hbK hn
    exact ⟨hag.2.2.2 b hbK hba, hba⟩
  · have hbH := (allK b hbK).2.1
    exact ⟨hbH, below_of_not_inc hH ha hbH hn⟩

/-- Rank gives one containing stage. Bounded Separation selects all stages
containing x inside the witnessing hierarchy. Its least member is least
globally by comparison of subhierarchies. -/
theorem rank_exists_unique (h : BaseProperties E) (x : M) : ∃! r, RankOf E x r := by
  obtain ⟨r,⟨H,hH,hr⟩,hxr⟩ := h.rank x
  obtain ⟨a,ha,hxa,hmin⟩ := least h hH (Included E x)
    (bdef_inc (.constant x) (.var 0)) ⟨r, hr, hxr⟩
  have hleast : RankOf E x a := by
    refine ⟨⟨H,hH,ha⟩, hxa, fun b hb hxb => ?_⟩
    by_contra hn
    exact hn (hmin b (earlier_stage h hH ha hb hn).1 hxb)
  exact ⟨a, hleast, fun b hb => rank_unique h.ext hb hleast⟩

/-- The strict comparison coincides with the existence of a stage that
contains x as a subset but does not contain y as a subset. -/
theorem cmp_iff_separating_stage (h : BaseProperties E) (x y : M) :
    cmp.eval E Empty.elim ![x,y] ↔
      ∃ r, Stage E r ∧ Included E x r ∧ ¬ Included E y r := by
  rw [eval_cmp]
  constructor
  · rintro ⟨a,b,ha,hb,_,hn⟩
    exact ⟨a, ha.1, ha.2.1, fun hya => hn (hb.2.2 a ha.1 hya)⟩
  · rintro ⟨r,hr,hxr,hnyr⟩
    obtain ⟨a,ha,_⟩ := rank_exists_unique h x
    obtain ⟨b,hb,_⟩ := rank_exists_unique h y
    have hba : ¬ Included E b a := fun hba =>
      hnyr (inc_trans hb.2.1 (inc_trans hba (ha.2.2 r hr hxr)))
    obtain ⟨H,hH,hbH⟩ := hb.1
    exact ⟨a,b,ha,hb,(earlier_stage h hH hbH ha.1 hba).2⟩

end StrictHomogeneity.MacLane
