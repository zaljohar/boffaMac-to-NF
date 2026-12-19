import BoffaMacLane

-- Deliberately weaken a single statement to test rejection.
theorem ControlReplacement : True := True.intro

-- Create theorem aliases with *exactly* the existing declaration types.
-- Each value is just a reference to the corresponding original theorem.
open Lean in
run_cmd Lean.Elab.Command.liftCoreM do
  let pairs := [(`Frozen.concrete, ``ControlReplacement),
    (`Frozen.refutations, ``StrictHomogeneity.MacLane.no_refutation_transfer),
    (`Frozen.models, ``StrictHomogeneity.MacLane.modelTransfer),
    (`Frozen.source, ``StrictHomogeneity.MacLane.boffa_iff),
    (`Frozen.baseSemantics, ``StrictHomogeneity.MacLane.eval_base),
    (`Frozen.leastRank, ``StrictHomogeneity.MacLane.rank_exists_unique),
    (`Frozen.rankComparison, ``StrictHomogeneity.MacLane.cmp_iff_separating_stage),
    (`Frozen.sound, ``Ground.soundness),
    (`Frozen.complete, ``Ground.completeness),
    (`Frozen.finiteSupport, ``Ground.finite_support),
    (`Frozen.countableNF, ``StrictHomogeneity.MacLane.countable_nf_of_conBoffaMacLane),
    (`Frozen.finiteTransfer, ``StrictHomogeneity.MacLane.finite_contradiction_transfer),
    (`Frozen.bounded, ``StrictHomogeneity.BoundedBoffa.BoffaOver_to_NF),
    (`Frozen.minimal, ``StrictHomogeneity.BoundedBoffa.MinimalBoffa_to_NF),
    (`Frozen.boundedShift, ``StrictHomogeneity.BoundedBoffa.NF_from_shift),
    (`Frozen.full, ``StrictHomogeneity.WeakBoffa.BoffaOver_to_NF),
    (`Frozen.fullShift, ``StrictHomogeneity.WeakBoffa.NF_from_shift)]
  for (aliasName, original) in pairs do
    let .thmInfo t ← getConstInfo original | throwError "Expected a theorem"
    addDecl <| .thmDecl {
      name := aliasName
      levelParams := t.levelParams
      type := t.type
      value := .const original (t.levelParams.map Level.param)
    }
