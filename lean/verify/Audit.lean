import BipyramidResonance

open Lean

set_option pp.proofs false
set_option pp.funBinderTypes true
set_option pp.fullNames true

#check BP.bipyramid_resonance
#check BP.convex_bipyramid
#check BP.tuned_witness
#check BP.rational_gram_derivative
#check BP.rational_four_cycle
#check BP.real_four_cycle
#print axioms BP.bipyramid_resonance
#print axioms BP.convex_bipyramid
#print axioms BP.tuned_witness
#print axioms BP.rational_gram_derivative
#print axioms BP.rational_four_cycle
#print axioms BP.real_four_cycle

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut found : NameSet := {}
  let mut count : Nat := 0
  let mut decls : Nat := 0
  let mut proofs : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless mod == `BipyramidResonance || mod.toString.startsWith "BP" do continue
    count := count + 1
    for info in data.constants do
      if let .axiomInfo _ := info then throwError "Postulate {info.name}"
      for ax in ← collectAxioms info.name do
        unless allowed.contains ax do throwError "{info.name} uses {ax}"
        found := found.insert ax
      decls := decls + 1
      if info.isTheorem then proofs := proofs + 1
    logInfo m!"Audited {mod} ({data.constants.size} declarations)"
  for ax in allowed do
    unless found.contains ax do throwError "Expected dependency missing {ax}"
  logInfo m!"{count} modules, {decls} declarations, {proofs} theorems"
  logInfo m!"Axiom union {found.toList}"
  for name in #[``BP.bipyramid_resonance, ``BP.convex_bipyramid, ``BP.tuned_witness,
      ``BP.rational_gram_derivative, ``BP.rational_four_cycle, ``BP.real_four_cycle] do
    let some (.thmInfo info) := env.find? name | throwError "Missing theorem {name}"
    let used := info.type.getUsedConstants
    for c in used do
      let some idx := env.getModuleIdxFor? c | throwError "Unknown constant {c}"
      let mod := env.header.moduleNames[idx.toNat]!
      unless #[`Init, `Lean, `Std, `Mathlib].any (·.isPrefixOf mod) do
        throwError "{name} mentions {c} from {mod} in its statement"
    logInfo m!"Native type {name} ({used.size} constants) {used.toList}"
