import Noise.CrossFinal
import Noise.CrossProj

open Halfspace.Noise
#check (end_cross : EndCross)
#check (end_projections : EndProjections)
#print axioms end_cross
#print axioms end_projections

/-! Every declaration of the files Noise/Cross*.lean, against the three standard axioms. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ok := [``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (mod, data) in env.header.moduleNames.zip env.header.moduleData do
    if mod.toString.startsWith "Noise.Cross" then
      for name in data.constNames do
        count := count + 1
        let ax ← liftCoreM (collectAxioms name)
        unless ax.all (ok.contains ·) do throwError "{name}: {ax}"
  logInfo m!"{count} declarations, only {ok}"
