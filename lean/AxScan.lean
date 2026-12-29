import Lean
import RibbonSharp.Value
import RibbonSharp.Upper
open Lean
-- independent closure walk: does not use the axiom table stored in the .olean files
partial def walk (env : Environment) (todo : List Name) (seen : NameSet) (ax : NameSet) (odd : NameSet) : NameSet × NameSet × NameSet :=
  match todo with
  | [] => (seen,ax,odd)
  | c::t =>
    if seen.contains c then walk env t seen ax odd else
    let seen := seen.insert c
    match env.find? c with
    | none => walk env t seen ax (odd.insert c)
    | some i =>
      let ax := if i.isAxiom then ax.insert c else ax
      let odd := if i.isUnsafe || i.isPartial then odd.insert c else odd
      let more := match i with | .inductInfo v => v.ctors | .recInfo v => v.all | .ctorInfo v => [v.induct] | _ => []
      walk env (i.getUsedConstantsAsSet.toList ++ more ++ t) seen ax odd
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut thms : Nat := 0
  let mut defs : Nat := 0
  let mut names : Array Name := #[]
  let all : Array (Name × ConstantInfo) := env.constants.fold (fun a n i => a.push (n,i)) #[]
  for (n,i) in all do
    match env.getModuleIdxFor? n with
    | none => pure ()
    | some k =>
      let m := env.header.moduleNames[k.toNat]!
      if (`RibbonSharp).isPrefixOf m || (`RibbonSchur).isPrefixOf m then
        if i.isTheorem && !n.isInternalDetail then roots := roots.push n
        unless n.isInternalDetail do
          if i.isTheorem then thms := thms+1; names := names.push n
          else defs := defs+1
  let (seen,ax,odd) := walk env roots.toList {} {} {}
  logInfo m!"ROOTS={roots.size} THEOREMS={thms} OTHER={defs} CLOSURE={seen.toList.length} AXIOMS={ax.toList} ODD={odd.toList}"
  let mut dirty : Array (Name × Array Name) := #[]
  for n in names do
    let a ← Lean.collectAxioms n
    unless a.isEmpty do dirty := dirty.push (n,a)
  logInfo m!"PRINT_AXIOMS_DIRTY={dirty}"
open RibbonSharp
#print axioms exact_separation
#print axioms exact_exposure
#print axioms separation_depth
#print axioms exposure_depth
#print axioms unit_difference
#print axioms unit_count
#print axioms sharp_convex
#check @separation_depth
#check @exposure_depth
#check @unit_difference
#check @unit_count
#check @sharp_convex
#check @separation_three
#check @separation_four
#print Separates
#print Exposes
#print Covers
#print Adm
#print Good
#print B
