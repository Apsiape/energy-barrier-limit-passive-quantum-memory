import Solution
import Lean
open Lean

set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let expected ← IO.FS.lines "scripts/modules.txt"
  let mut seen := 0
  let mut total := 0
  let mut thms := 0
  for m in env.header.moduleNames, md in env.header.moduleData do
    if expected.contains m.toString then
      seen := seen + 1
      for n in md.constNames do
        let axs ← collectAxioms n
        for ax in axs do
          unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
            throwError "Unexpected dependency {ax} in {n}"
        let some info := env.find? n | throwError "Missing {n}"
        if info.isTheorem then thms := thms + 1
        let nm := n.toString
        unless Syntax.decodeNameLit ("`" ++ nm) == some n do
          throwError "Name round trip failed {n}"
        IO.println s!"{m}\t{if info.isTheorem then "thm" else "decl"}\t{nm}\t{axs}"
        total := total + 1
  unless seen == expected.size && total > 0 do
    throwError "Incomplete module coverage ({seen} of {expected.size})"
  IO.println s!"PASS {seen} modules, {total} compiled declarations, {thms} theorem constants"
