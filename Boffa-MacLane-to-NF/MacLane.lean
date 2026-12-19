import StrictHomogeneity

/-!
# Boffa over Mac Lane set theory without Choice, with Rank

This file is a supplement to the submitted project. The pure language has only
membership and logical equality. The Rank convention follows M. Randall Holmes,
*The usual model construction for NFU preserves information*, pp. 9–10,
https://randall-holmes.github.io/Drafts/preserves3.pdf#page=9 .

A subhierarchy is ordered by inclusion. The least stage is empty, immediate
successors are powersets, and the union of any internal subfamily with no
greatest member is its supremum in the hierarchy. This includes the empty
subfamily. All quantifiers, including those over subfamilies, range over the
first-order model. A set has rank r when r is the least stage containing it
as a subset. In particular the empty set has rank the empty stage.

The final transfer is conditional on satisfiability of the Boffa extension.
No source model is assumed as an additional constant or constructed here.
-/

namespace StrictHomogeneity.MacLane

open DefinableMaps CoherentTagged BoundedBoffa
variable {M : Type} {E : M → M → Prop} {n : ℕ}

/- Pure set-theoretic predicates, evaluated with the model's own membership. -/
def Included (E : M → M → Prop) (a b : M) : Prop :=
  ∀ x, E x a → E x b

def Proper (E : M → M → Prop) (a b : M) : Prop :=
  Included E a b ∧ ¬ Included E b a

def IsTransitive (E : M → M → Prop) (t : M) : Prop :=
  ∀ z, E z t → Included E z t

def TransitiveContainment (E : M → M → Prop) : Prop :=
  ∀ a, ∃ t, Included E a t ∧ IsTransitive E t

def StartsAtEmpty (E : M → M → Prop) (H : M) : Prop :=
  ∃ r, E r H ∧ ∀ x, ¬ E x r

/-- Inclusion is reflexive and transitive. Extensionality gives antisymmetry. -/
def LinearStages (E : M → M → Prop) (H : M) : Prop :=
  ∀ a, E a H → ∀ b, E b H → (¬ Included E a b → Included E b a)

def WellOrderedStages (E : M → M → Prop) (H : M) : Prop :=
  ∀ A, Included E A H → (∃ a, E a A) →
    ∃ r, E r A ∧ ∀ s, E s A → Included E r s

def Immediate (E : M → M → Prop) (H a b : M) : Prop :=
  Proper E a b ∧ ∀ s, E s H → Proper E a s → Included E b s

def SuccessorStages (E : M → M → Prop) (H : M) : Prop :=
  ∀ a, E a H → ∀ b, E b H → Immediate E H a b → IsPowerSet E b a

def NoGreatest (E : M → M → Prop) (A : M) : Prop :=
  ∀ a, E a A → ∃ b, E b A ∧ Proper E a b

/-- A union in H is necessarily the inclusion supremum in H. -/
def LimitStages (E : M → M → Prop) (H : M) : Prop :=
  ∀ A, Included E A H → NoGreatest E A → ∃ r, E r H ∧ UnionGraph E r A

def Subhierarchy (E : M → M → Prop) (H : M) : Prop :=
  StartsAtEmpty E H ∧ LinearStages E H ∧ WellOrderedStages E H ∧
    SuccessorStages E H ∧ LimitStages E H

def Stage (E : M → M → Prop) (r : M) : Prop :=
  ∃ H, Subhierarchy E H ∧ E r H

def RankAxiom (E : M → M → Prop) : Prop :=
  ∀ x, ∃ r, Stage E r ∧ Included E x r

def RankOf (E : M → M → Prop) (x r : M) : Prop :=
  Stage E r ∧ Included E x r ∧
    ∀ s, Stage E s → Included E x s → Included E r s

def LowerRank (E : M → M → Prop) (x y : M) : Prop :=
  ∃ r s, RankOf E x r ∧ RankOf E y s ∧ Proper E r s

/- Formulas use Fin.last for each new variable and Fin.castSucc for old ones. -/
def incF (a b : Fin n) : Fml Empty n :=
  .all (.imp (.mem (.var (Fin.last n)) (.var a.castSucc))
    (.mem (.var (Fin.last n)) (.var b.castSucc)))

def properF (a b : Fin n) : Fml Empty n :=
  .conj (incF a b) (incF b a).neg

def transF (t : Fin n) : Fml Empty n :=
  .all (.imp (.mem (.var (Fin.last n)) (.var t.castSucc))
    (incF (Fin.last n) t.castSucc))

def transitiveContainmentSentence : Fml Empty 0 :=
  .all (.ex (.conj (incF 0 1) (transF 1)))

def startF (H : Fin n) : Fml Empty n :=
  .ex (.conj (.mem (.var (Fin.last n)) (.var H.castSucc))
    (.all (.neg (.mem (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc)))))

def linearF (H : Fin n) : Fml Empty n :=
  .all (.imp (.mem (.var (Fin.last n)) (.var H.castSucc))
    (.all (.imp (.mem (.var (Fin.last (n+1))) (.var H.castSucc.castSucc))
      (.imp (incF (Fin.last n).castSucc (Fin.last (n+1))).neg
        (incF (Fin.last (n+1)) (Fin.last n).castSucc)))))

def wellOrderedF (H : Fin n) : Fml Empty n :=
  .all (.imp (incF (Fin.last n) H.castSucc)
    (.imp (.ex (.mem (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc)))
      (.ex (.conj (.mem (.var (Fin.last (n+1))) (.var (Fin.last n).castSucc))
        (.all (.imp (.mem (.var (Fin.last (n+2))) (.var (Fin.last n).castSucc.castSucc))
          (incF (Fin.last (n+1)).castSucc (Fin.last (n+2)))))))))

def immediateF (H a b : Fin n) : Fml Empty n :=
  .conj (properF a b)
    (.all (.imp (.mem (.var (Fin.last n)) (.var H.castSucc))
      (.imp (properF a.castSucc (Fin.last n)) (incF b.castSucc (Fin.last n)))))

def powF (p a : Fin n) : Fml Empty n :=
  .all (.iff' (.mem (.var (Fin.last n)) (.var p.castSucc))
    (incF (Fin.last n) a.castSucc))

def successorsF (H : Fin n) : Fml Empty n :=
  .all (.imp (.mem (.var (Fin.last n)) (.var H.castSucc))
    (.all (.imp (.mem (.var (Fin.last (n+1))) (.var H.castSucc.castSucc))
      (.imp (immediateF H.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
        (powF (Fin.last (n+1)) (Fin.last n).castSucc)))))

def noGreatestF (A : Fin n) : Fml Empty n :=
  .all (.imp (.mem (.var (Fin.last n)) (.var A.castSucc))
    (.ex (.conj (.mem (.var (Fin.last (n+1))) (.var A.castSucc.castSucc))
      (properF (Fin.last n).castSucc (Fin.last (n+1))))))

def limitsF (H : Fin n) : Fml Empty n :=
  .all (.imp (incF (Fin.last n) H.castSucc)
    (.imp (noGreatestF (Fin.last n))
      (.ex (.conj (.mem (.var (Fin.last (n+1))) (.var H.castSucc.castSucc))
        (Fml.unionGraph (Fin.last (n+1)) (Fin.last n).castSucc)))))

def hierarchyF (H : Fin n) : Fml Empty n :=
  .conj (startF H) (.conj (linearF H) (.conj (wellOrderedF H)
    (.conj (successorsF H) (limitsF H))))

def stageF (r : Fin n) : Fml Empty n :=
  .ex (.conj (hierarchyF (Fin.last n)) (.mem (.var r.castSucc) (.var (Fin.last n))))

def rankSentence : Fml Empty 0 :=
  .all (.ex (.conj (stageF 1) (incF 0 1)))

def rankOfF (x r : Fin n) : Fml Empty n :=
  .conj (stageF r) (.conj (incF x r)
    (.all (.imp (stageF (Fin.last n))
      (.imp (incF x.castSucc (Fin.last n)) (incF r.castSucc (Fin.last n))))))

/-- Pure two-variable formula comparing the least stages of x and y. -/
def cmp : Fml Empty 2 :=
  .ex (.ex (.conj (rankOfF 0 2) (.conj (rankOfF 1 3) (properF 2 3))))

/- Check the interpretation of every new formula, including the variable order. -/
@[local simp] theorem eval_incF (a b : Fin n) (v : Fin n → M) :
    (incF a b).eval E Empty.elim v ↔ Included E (v a) (v b) := by
  simp [incF, Included, Fml.eval, Atom.eval]

@[local simp] theorem eval_properF (a b : Fin n) (v : Fin n → M) :
    (properF a b).eval E Empty.elim v ↔ Proper E (v a) (v b) := by
  simp [properF, Proper]

@[local simp] theorem eval_transF (t : Fin n) (v : Fin n → M) :
    (transF t).eval E Empty.elim v ↔ IsTransitive E (v t) := by
  simp [transF, IsTransitive, Fml.eval, Atom.eval]

theorem eval_transitiveContainmentSentence (E : M → M → Prop) :
    transitiveContainmentSentence.eval E Empty.elim Fin.elim0 ↔ TransitiveContainment E := by
  simp [transitiveContainmentSentence, TransitiveContainment, Fml.eval, Fin.snoc]

@[local simp] theorem eval_startF (H : Fin n) (v : Fin n → M) :
    (startF H).eval E Empty.elim v ↔ StartsAtEmpty E (v H) := by
  simp [startF, StartsAtEmpty, Fml.eval, Atom.eval]

@[local simp] theorem eval_linearF (H : Fin n) (v : Fin n → M) :
    (linearF H).eval E Empty.elim v ↔ LinearStages E (v H) := by
  simp [linearF, LinearStages, Fml.eval, Atom.eval]

@[local simp] theorem eval_wellOrderedF (H : Fin n) (v : Fin n → M) :
    (wellOrderedF H).eval E Empty.elim v ↔ WellOrderedStages E (v H) := by
  simp only [wellOrderedF, WellOrderedStages, Fml.eval, Fml.eval_ex, Fml.eval_conj,
    eval_incF, Atom.eval, Fin.snoc_castSucc, Fin.snoc_last]

@[local simp] theorem eval_immediateF (H a b : Fin n) (v : Fin n → M) :
    (immediateF H a b).eval E Empty.elim v ↔ Immediate E (v H) (v a) (v b) := by
  simp [immediateF, Immediate, Fml.eval, Atom.eval]

@[local simp] theorem eval_powF (p a : Fin n) (v : Fin n → M) :
    (powF p a).eval E Empty.elim v ↔ IsPowerSet E (v p) (v a) := by
  simp [powF, IsPowerSet, Fml.eval, Atom.eval, Included]

@[local simp] theorem eval_successorsF (H : Fin n) (v : Fin n → M) :
    (successorsF H).eval E Empty.elim v ↔ SuccessorStages E (v H) := by
  simp [successorsF, SuccessorStages, Fml.eval, Atom.eval]

@[local simp] theorem eval_noGreatestF (A : Fin n) (v : Fin n → M) :
    (noGreatestF A).eval E Empty.elim v ↔ NoGreatest E (v A) := by
  simp [noGreatestF, NoGreatest, Fml.eval, Atom.eval]

@[local simp] theorem eval_limitsF (H : Fin n) (v : Fin n → M) :
    (limitsF H).eval E Empty.elim v ↔ LimitStages E (v H) := by
  simp [limitsF, LimitStages, Fml.eval, Atom.eval]

@[local simp] theorem eval_hierarchyF (H : Fin n) (v : Fin n → M) :
    (hierarchyF H).eval E Empty.elim v ↔ Subhierarchy E (v H) := by
  simp [hierarchyF, Subhierarchy]

@[local simp] theorem eval_stageF (r : Fin n) (v : Fin n → M) :
    (stageF r).eval E Empty.elim v ↔ Stage E (v r) := by
  simp [stageF, Stage, Fml.eval, Atom.eval]

theorem eval_rankSentence (E : M → M → Prop) :
    rankSentence.eval E Empty.elim Fin.elim0 ↔ RankAxiom E := by
  simp [rankSentence, RankAxiom, Fml.eval, Fin.snoc]

@[local simp] theorem eval_rankOfF (x r : Fin n) (v : Fin n → M) :
    (rankOfF x r).eval E Empty.elim v ↔ RankOf E (v x) (v r) := by
  simp [rankOfF, RankOf, Fml.eval]

theorem eval_cmp (E : M → M → Prop) (x y : M) :
    cmp.eval E Empty.elim ![x,y] ↔ LowerRank E x y := by
  simp [cmp, LowerRank]

/-- The initial stage has the least possible rank, even for an empty input. -/
theorem empty_rank (he : Extensional E) (h : RankAxiom E)
    {e : M} (hempty : ∀ x, ¬ E x e) : RankOf E e e := by
  obtain ⟨r, ⟨H, hH, _⟩, _⟩ := h e
  obtain ⟨z, hz, hz0⟩ := hH.1
  have hze : z = e := he _ _ (fun x => iff_of_false (hz0 x) (hempty x))
  exact ⟨⟨H,hH,hze ▸ hz⟩, fun _ h => h, fun _ _ _ x hx => (hempty x hx).elim⟩

theorem rank_unique (he : Extensional E) {x r s : M}
    (hr : RankOf E x r) (hs : RankOf E x s) : r = s :=
  he _ _ (fun z => ⟨hr.2.2 s hs.1 hs.2.1 z, hs.2.2 r hr.1 hr.2.1 z⟩)

theorem cmp_irrefl (E : M → M → Prop) (x : M) :
    ¬ cmp.eval E Empty.elim ![x,x] := by
  intro h
  obtain ⟨r, s, hr, hs, _, hn⟩ := (eval_cmp E x x).mp h
  exact hn (hs.2.2 r hr.1 hr.2.1)

theorem cmp_trans (E : M → M → Prop) {x y z : M}
    (h : cmp.eval E Empty.elim ![x,y]) (g : cmp.eval E Empty.elim ![y,z]) :
    cmp.eval E Empty.elim ![x,z] := by
  obtain ⟨a, b, ha, hb, hab, hba⟩ := (eval_cmp E x y).mp h
  obtain ⟨c, d, hc, hd, hcd, _⟩ := (eval_cmp E y z).mp g
  have hbd : Included E b d := fun u hu => hcd u (hb.2.2 c hc.1 hc.2.1 u hu)
  exact (eval_cmp E x z).mpr ⟨a,d,ha,hd,
    fun u hu => hbd u (hab u hu), fun hda => hba (fun u hu => hda u (hbd u hu))⟩

/-- Mac Lane without Choice (including transitive containment), plus Rank.
All Separation instances use only the pure language and syntactic Δ₀ guards. -/
inductive BaseAxiom : Fml Empty 0 → Prop where
  | ext : BaseAxiom extensionalitySentence
  | empty : BaseAxiom emptySentence
  | pair : BaseAxiom pairingSentence
  | union : BaseAxiom unionSentence
  | power : BaseAxiom powerSetSentence
  | infinity : BaseAxiom ExactZF.infinitySentence
  | foundation : BaseAxiom foundationSentence
  | transitive : BaseAxiom transitiveContainmentSentence
  | separation (n : ℕ) (φ : Fml Empty (n+1)) (hφ : Delta0 φ) :
      BaseAxiom (separationSentence φ)
  | rank : BaseAxiom rankSentence

def base : Set (Fml Empty 0) := {φ | BaseAxiom φ}

theorem core : BoundedBoffa.Core base :=
  ⟨.ext, .pair, .power, BaseAxiom.separation⟩

/-- Semantics of the entire base in the given membership relation. -/
structure BaseProperties (E : M → M → Prop) : Prop where
  ext : Extensional E
  empty : ∃ a, ∀ x, ¬ E x a
  pair : HasPairs E
  union : HasUnions E
  power : HasPowerSets E
  infinity : ∃ a, (∃ e, (∀ x, ¬ E x e) ∧ E e a) ∧
    ∀ x, E x a → ∃ y, E y a ∧ Successor E x y
  foundation : ∀ a, (∃ x, E x a) → ∃ y, E y a ∧ ∀ z, E z y → ¬ E z a
  transitive : TransitiveContainment E
  separation : BoundedSeparation E
  rank : RankAxiom E

theorem eval_base (E : M → M → Prop) :
    (∀ φ ∈ base, φ.eval E Empty.elim Fin.elim0) ↔ BaseProperties E := by
  constructor
  · intro h
    exact ⟨(eval_extensionality E).mp (h _ .ext),
      (eval_emptySentence E).mp (h _ .empty), eval_pairingSentence.mp (h _ .pair),
      eval_unionSentence.mp (h _ .union), (eval_powerSetSentence E).mp (h _ .power),
      ExactZF.eval_infinitySentence.mp (h _ .infinity),
      eval_foundationSentence.mp (h _ .foundation),
      (eval_transitiveContainmentSentence E).mp (h _ .transitive),
      boundedSeparation_of_axioms base core.2.2.2 h,
      (eval_rankSentence E).mp (h _ .rank)⟩
  · intro h φ hφ
    cases hφ with
    | ext => exact (eval_extensionality E).mpr h.ext
    | empty => exact (eval_emptySentence E).mpr h.empty
    | pair => exact eval_pairingSentence.mpr h.pair
    | union => exact eval_unionSentence.mpr h.union
    | power => exact (eval_powerSetSentence E).mpr h.power
    | infinity => exact ExactZF.eval_infinitySentence.mpr h.infinity
    | foundation => exact eval_foundationSentence.mpr h.foundation
    | transitive => exact (eval_transitiveContainmentSentence E).mpr h.transitive
    | rank => exact (eval_rankSentence E).mpr h.rank
    | separation n ψ dψ =>
      apply (eval_closeAll (separationOpen ψ)).2
      intro v
      let w : Fin n → M := v ∘ Fin.castSucc
      have hv : Fin.snoc w (v (Fin.last n)) = v := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [w]
      rw [← hv]
      exact (eval_separationOpen ψ w _).2 (h.separation n ψ dψ _ w)

def boffa := WeakBoffa.BoffaOver base cmp

/-- The concrete extension uses only the three original Boffa clauses. -/
theorem modelTransfer : boffa.IsSatisfiable → WeakBoffa.NFTheory.IsSatisfiable :=
  BoundedBoffa.BoffaOver_to_NF base cmp core

open ExactFO ExactFO.Source FirstOrder Language

theorem cardinal_iff (D : Type) [(lang Empty).Structure D]
    (hp : HasPairs (rel (C := Empty) D)) (he : Extensional (rel (C := Empty) D))
    (j : D ≃ D) (hj : (⇑j) = shift (C := Empty) D) :
    D ⊨ cardinalAx cmp ↔ ScottShift hp (LowerRank (rel (C := Empty) D)) j := by
  have hcmp : (fun x y => cmp.eval (rel (C := Empty) D) Empty.elim ![x,y]) =
      LowerRank (rel (C := Empty) D) := by
    funext x y
    exact propext (eval_cmp _ _ _)
  rw [ExactFO.sentence_eval]
  simp only [cardinalAx, sat_ex, sat_inf, sat_mem, sat_scottFO hp he, sat_powerFO,
    val_v, val_f, ScottShift, hj, hcmp]
  rfl

/-- The exact semantics of the concrete first-order source, with the
least-stage comparison substituted in both Scott cardinals. -/
theorem boffa_iff :
    boffa.IsSatisfiable ↔
    ∃ (D : Type) (_ : Nonempty D) (R : D → D → Prop) (h : BaseProperties R)
      (j : D ≃ D), (∀ x y, R (j x) (j y) ↔ R x y) ∧ ScottShift h.pair (LowerRank R) j := by
  constructor
  · rintro ⟨D⟩
    let R := rel (C := Empty) D
    have hr {φ : (lang Empty).Sentence} (h : φ ∈ boffa) : D ⊨ φ :=
      Theory.realize_sentence_of_mem _ h
    have hb : BaseProperties R := (eval_base R).mp
      (fun φ h => (eval_pure φ).1 (hr (Or.inl ⟨φ,h,rfl⟩)))
    let j : D ≃ D := Equiv.ofBijective (shift (C := Empty) D)
      (eval_bijectiveAx.mp (hr (Or.inr (by simp))))
    refine ⟨D, inferInstance, R, hb, j, ?_, ?_⟩
    · exact fun x y => (eval_automorphismAx.mp (hr (Or.inr (by simp))) x y).symm
    · exact (cardinal_iff D hb.pair hb.ext j rfl).mp (hr (Or.inr (by simp)))
  · rintro ⟨D, hD, R, hb, j, hj, hsc⟩
    let : (lang Empty).Structure D := ExactFO.structureOn R Empty.elim j
    have : D ⊨ boffa := by
      apply (Theory.model_iff _).mpr
      rintro φ (⟨ψ,hψ,rfl⟩ | h)
      · exact (eval_pure ψ).mpr ((eval_base R).mpr hb ψ hψ)
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with rfl | rfl | rfl
        · exact eval_bijectiveAx.mpr j.bijective
        · exact eval_automorphismAx.mpr (fun x y => (hj x y).symm)
        · exact (cardinal_iff D hb.pair hb.ext j rfl).mpr hsc
    exact Theory.Model.isSatisfiable D

end StrictHomogeneity.MacLane
