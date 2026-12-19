import BoffaMacLane

/- Reference statements for this release, sharing the checked project definitions.
The comparator sees separately exported aliases of the actual declaration types. -/
open StrictHomogeneity StrictHomogeneity.DefinableMaps StrictHomogeneity.CoherentTagged
open StrictHomogeneity.MacLane FirstOrder Language
namespace Frozen

theorem concrete :
    Ground.Consistent boffa → Ground.Consistent WeakBoffa.NFTheory := by
  intro h
  exact target_consistency_iff.mpr (modelTransfer (source_consistency_iff.mp h))

theorem refutations :
    (¬ Tableau.Refute (Ground.Bad boffa) Ground.supp Ground.inst []) →
    (¬ Tableau.Refute (Ground.Bad WeakBoffa.NFTheory) Ground.supp Ground.inst []) :=
  concrete

theorem models : boffa.IsSatisfiable → WeakBoffa.NFTheory.IsSatisfiable :=
  BoundedBoffa.BoffaOver_to_NF base cmp core

theorem source :
    boffa.IsSatisfiable ↔
    ∃ (D : Type) (_ : Nonempty D) (R : D → D → Prop) (h : BaseProperties R)
      (j : D ≃ D), (∀ x y, R (j x) (j y) ↔ R x y) ∧ ScottShift h.pair (LowerRank R) j :=
  boffa_iff

theorem baseSemantics {M : Type} (E : M → M → Prop) :
    (∀ φ ∈ base, φ.eval E Empty.elim Fin.elim0) ↔ BaseProperties E :=
  (BoffaAudit.axiom_fidelity E).1

theorem leastRank {M : Type} {E : M → M → Prop} (h : BaseProperties E) (x : M) :
    ∃! r, RankOf E x r :=
  ((BoffaAudit.axiom_fidelity E).2 h).1 x

theorem rankComparison {M : Type} {E : M → M → Prop}
    (h : BaseProperties E) (x y : M) :
    cmp.eval E Empty.elim ![x,y] ↔
      ∃ r, Stage E r ∧ Included E x r ∧ ¬ Included E y r :=
  ((BoffaAudit.axiom_fidelity E).2 h).2 x y

theorem sound {L : FirstOrder.Language.{0,0}} {T : L.Theory} (h : T.IsSatisfiable) :
    Ground.Consistent T :=
  Ground.soundness h

theorem complete {L : FirstOrder.Language.{0,0}} {T : L.Theory}
    [Countable L.Symbols] (h : Ground.Consistent T) : T.IsSatisfiable :=
  Ground.consistent_iff_satisfiable.mp h

theorem finiteSupport {L : FirstOrder.Language.{0,0}} {T : L.Theory}
    {Γ : List (Bool × Ground.Node L)} (h : Ground.Derivation T Γ) :
    ∃ s : Finset L.Sentence, (s : L.Theory) ⊆ T ∧
      ∀ U : L.Theory, (s : L.Theory) ⊆ U → Ground.Derivation U Γ :=
  Ground.finite_support h

theorem countableNF (h : Ground.Consistent boffa) :
    ∃ D : Theory.ModelType.{0,0,0} WeakBoffa.NFTheory, Countable D := by
  letI := target_countable
  exact Ground.countable_model (concrete h)

theorem finiteTransfer (h : Ground.Derivation WeakBoffa.NFTheory []) :
    ∃ s : Finset (ExactFO.lang Empty).Sentence, (s : (ExactFO.lang Empty).Theory) ⊆ boffa ∧
      Ground.Derivation (s : (ExactFO.lang Empty).Theory) [] :=
  BoffaAudit.syntactic.2 h

theorem bounded (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hcore : BoundedBoffa.Core S) (h : (WeakBoffa.BoffaOver S cmp).IsSatisfiable) :
    WeakBoffa.NFTheory.IsSatisfiable :=
  BoundedBoffa.BoffaOver_to_NF S cmp hcore h

theorem minimal (cmp : Fml Empty 2)
    (h : (WeakBoffa.BoffaOver BoundedBoffa.MinimalPure cmp).IsSatisfiable) :
    WeakBoffa.NFTheory.IsSatisfiable :=
  BoundedBoffa.MinimalBoffa_to_NF cmp h

theorem boundedShift {M : Type} {E : M → M → Prop} [Nonempty M]
    (he : Extensional E) (hp : HasPowerSets E)
    (hpair : HasPairs E) (sep : BoundedBoffa.BoundedSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (lowerRank : M → M → Prop) (shift : ScottShift hpair lowerRank j) :
    ∃ H : BoundedBoffa.Ascending E, NFModel H.collapsed :=
  BoundedBoffa.NF_from_shift he hp hpair sep j hj lowerRank shift

theorem full (S : Set (Fml Empty 0)) (cmp : Fml Empty 2)
    (hcore : WeakBoffa.Core S) (h : (WeakBoffa.BoffaOver S cmp).IsSatisfiable) :
    WeakBoffa.NFTheory.IsSatisfiable :=
  WeakBoffa.BoffaOver_to_NF S cmp hcore h

theorem fullShift {M : Type} {E : M → M → Prop} [Nonempty M]
    (he : Extensional E) (hp : HasPowerSets E)
    (hpair : HasPairs E) (sep : PureSeparation E)
    (j : M ≃ M) (hj : ∀ x y, E (j x) (j y) ↔ E x y)
    (lowerRank : M → M → Prop) (shift : ScottShift hpair lowerRank j) :
    ∃ H : WeakBoffa.Ascending E, NFModel H.collapsed :=
  WeakBoffa.NF_from_shift he hp hpair sep j hj lowerRank shift
end Frozen
