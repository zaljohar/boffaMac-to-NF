import BoffaMacLane
import Lean

/- Run from the built project with
   lake env lean --trust=0 ../docs/dependencies/Extract.lean > nodes.tsv
   Each row gives a safe declaration, its module and kind, then direct project dependencies. -/
open Lean
namespace ProjectDependencies

private def owned (m : Name) : Bool :=
  (`StrictHomogeneity).isPrefixOf m ||
  [`BoffaMacLane, `MacLane, `RankExistence, `Tableau, `Ground, `Clauses,
   `TermModel, `Realization, `Completeness, `Consistency, `TransferTests, `Audits].contains m

private def kind : ConstantInfo → String
  | .thmInfo _ => "thm"
  | .defnInfo _ => "def"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "recursor"
  | .axiomInfo _ => "axiom"
  | .quotInfo _ => "quot"

-- Same type, proof, body and inductive references as verification/Inventory.lean.
private def dependencies (ci : ConstantInfo) : NameSet := Id.run do
  let mut ds := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then ds := ds ++ v.getUsedConstants
  match ci with
  | .inductInfo v => ds := ds ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => ds := ds.push v.induct
  | .recInfo v =>
    ds := ds ++ v.all.toArray
    for r in v.rules do ds := ds.push r.ctor ++ r.rhs.getUsedConstants
  | _ => pure ()
  return .ofList ds.toList

set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut project : NameSet := {}
  let mut rows := #[]
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless owned m do continue
    for ci in md.constants do
      if ci.isUnsafe || ci.isPartial || project.contains ci.name then continue
      project := project.insert ci.name
      rows := rows.push (ci.name, m)
  let render := fun n => Name.toStringWithSep "." true n
  for (n, m) in rows do
    let some ci := env.checked.get.find? n | throwError "Missing kernel declaration {n}"
    let deps := (dependencies ci).toList.filter fun d => d != n && project.contains d
    IO.println (String.intercalate "\t" (["NODE", render n, render m, kind ci] ++ deps.map render))

end ProjectDependencies
