import BoffaMacLane
import Lean

/-!
# Kernel declaration inventory for Boffa-MacLane to NF

Run on the built aggregate with Lean 4.36 and trust level zero. Each EXPORT line gives
one independent root for leanexport. INVENTORY_EXPORT optionally names a plain text
output file for the same list. The list contains safe kernel records only. Compiler
symbols in extraConstNames have no separate kernel type or proof term.
-/
open Lean
namespace BoffaInventory

-- Module ownership includes private and generated names outside the public namespaces.
private def roots : List Name :=
  [`BoffaMacLane, `MacLane, `RankExistence, `Tableau, `Ground, `Clauses,
   `TermModel, `Realization, `Completeness, `Consistency, `TransferTests, `Audits]

private def components : List Name :=
  [`StrictHomogeneity, `StrictHomogeneity.BoffaFinite, `StrictHomogeneity.BoffaPermutations,
   `StrictHomogeneity.BoffaSeed, `StrictHomogeneity.BoundedBoffa,
   `StrictHomogeneity.CardinalTransport, `StrictHomogeneity.CoherentTagged,
   `StrictHomogeneity.DefinableBijections, `StrictHomogeneity.DefinableMaps,
   `StrictHomogeneity.Endpoints, `StrictHomogeneity.Equivalence,
   `StrictHomogeneity.ExactBoffa, `StrictHomogeneity.ExactCTIPH, `StrictHomogeneity.ExactZF,
   `StrictHomogeneity.FirstOrder, `StrictHomogeneity.Main, `StrictHomogeneity.PureReplacement,
   `StrictHomogeneity.Recoding, `StrictHomogeneity.ScottBridge, `StrictHomogeneity.SeparationBridge,
   `StrictHomogeneity.SingleFEndpoint, `StrictHomogeneity.Syntax,
   `StrictHomogeneity.TaggedPredication, `StrictHomogeneity.Theory, `StrictHomogeneity.Tower,
   `StrictHomogeneity.TowerConsistency, `StrictHomogeneity.TypedAmbiguity,
   `StrictHomogeneity.Typing, `StrictHomogeneity.WeakBoffa, `StrictHomogeneity.ZFSource]

private def expected : List Name := roots ++ components

private def owned (m : Name) : Bool :=
  (`StrictHomogeneity).isPrefixOf m || roots.contains m

private def endpoints : List Name :=
  [`StrictHomogeneity.MacLane.conNF_of_conBoffaMacLane,
   `StrictHomogeneity.BoundedBoffa.BoffaOver_to_NF,
   `StrictHomogeneity.BoundedBoffa.MinimalBoffa_to_NF,
   `StrictHomogeneity.BoundedBoffa.NF_from_shift,
   `StrictHomogeneity.WeakBoffa.BoffaOver_to_NF,
   `StrictHomogeneity.WeakBoffa.NF_from_shift]

private def allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]

-- Include the bodies of both opaque declarations and theorems. Constructors and
-- recursor equations contribute dependencies even when there is no ordinary body.
private def dependencies (ci : ConstantInfo) : Array Name := Id.run do
  let mut ds := ci.type.getUsedConstants
  if let some v := ci.value? (allowOpaque := true) then ds := ds ++ v.getUsedConstants
  match ci with
  | .inductInfo v => ds := ds ++ v.all.toArray ++ v.ctors.toArray
  | .ctorInfo v => ds := ds.push v.induct
  | .recInfo v =>
    ds := ds ++ v.all.toArray
    for r in v.rules do ds := ds.push r.ctor ++ r.rhs.getUsedConstants
  | _ => pure ()
  return ds

private def visit (env : Environment) (project : NameSet) (start : Array Name)
    (label : String) (listProject := false) : Elab.Command.CommandElabM Unit := do
  let mut seen : NameSet := {}
  let mut todo := start
  let mut axs : NameSet := {}
  let mut bad := #[]
  let mut members := #[]
  let mut thms := 0
  let mut privateCount := 0
  repeat
    let some n := todo.back? | break
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.checked.get.find? n | throwError "Missing dependency {n}"
    if project.contains n then
      members := members.push n
      if isPrivateName n then privateCount := privateCount + 1
      if let .thmInfo _ := ci then thms := thms + 1
    if ci.isUnsafe || ci.isPartial then bad := bad.push n
    if let .axiomInfo _ := ci then axs := axs.insert n
    for dep in dependencies ci do
      unless seen.contains dep do todo := todo.push dep
  IO.println s!"Closure {label} | records {seen.toList.length} | project {members.size} | project theorems {thms} | project private {privateCount}"
  IO.println s!"Axioms {axs.toList} | unsafe or partial {bad.size} | sorryAx {seen.contains ``sorryAx}"
  if listProject then
    for n in members do IO.println s!"DEPENDENCY\t{n}"
  if seen.contains ``sorryAx then throwError "Found sorryAx in {label}"
  unless bad.isEmpty do throwError "Unsafe or partial dependencies in {label} {bad}"
  for n in axs do
    unless allowed.contains n do throwError "Unexpected axiom in {label} {n}"

private def inventory (env : Environment) : Elab.Command.CommandElabM Unit := do
  let mut modules : NameSet := {}
  let mut project : NameSet := {}
  let mut safe : Array Name := #[]
  let mut excluded := #[]
  let mut thms := 0
  let mut privateCount := 0
  let mut extra := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    unless owned m do continue
    modules := modules.insert m
    extra := extra + md.extraConstNames.size
    IO.println s!"Module {m} | kernel records {md.constants.size} | extra compiler names {md.extraConstNames.size}"
    unless md.constNames.size == md.constants.size do throwError "Corrupt inventory in {m}"
    for n in md.constNames, ci in md.constants do
      unless n == ci.name do throwError "Unexpected declaration name in {m}"
      if project.contains n then
        IO.println s!"Repeated project record {m} {n}"
        continue
      project := project.insert n
      if ci.isUnsafe || ci.isPartial then
        excluded := excluded.push n
        continue
      safe := safe.push n
      if let .thmInfo _ := ci then thms := thms + 1
      if isPrivateName n then privateCount := privateCount + 1
  IO.println s!"Project modules {modules.toList.length} | safe records {safe.size} | theorems {thms} | private {privateCount} | unsafe or partial {excluded.size} | extra compiler names {extra}"
  for n in excluded do IO.println s!"EXCLUDED_UNSAFE_OR_PARTIAL\t{n}"
  let missing := expected.filter fun m => !modules.contains m
  unless missing.isEmpty do throwError "Project modules absent from the aggregate {missing}"
  if safe.isEmpty then throwError "No safe project declarations found"
  visit env project safe "all safe project declarations"
  for n in endpoints do
    unless project.contains n do throwError "Missing project endpoint {n}"
    let some (.thmInfo _) := env.checked.get.find? n | throwError "Expected a theorem {n}"
    visit env project #[n] (toString n) (n == endpoints.head!)
  -- Lean generates executable companions such as _unsafe_rec. These are listed above.
  -- The visit calls reject any unsafe or partial name reached from safe declarations.
  -- Use exactly the CLI name decoder used by LeanExport.lean.
  let mut lines := #[]
  for n in safe do
    let s := Name.toStringWithSep "." true n
    unless Syntax.decodeNameLit ("`" ++ s) == some n && !s.contains '\n' && !s.contains '\r' do
      throwError "Cannot round-trip exporter name {n}"
    lines := lines.push s
  for s in lines do IO.println s!"EXPORT\t{s}"
  if let some out ← IO.getEnv "INVENTORY_EXPORT" then
    IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")
  IO.println s!"INVENTORY_PASS with {safe.size} export roots"

set_option maxHeartbeats 0 in
run_cmd do inventory (← getEnv)
end BoffaInventory

set_option pp.universes true
#check @StrictHomogeneity.MacLane.conNF_of_conBoffaMacLane
#print axioms StrictHomogeneity.MacLane.conNF_of_conBoffaMacLane
