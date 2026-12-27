import Noise.SmoothMain

/-! Check every constant contributed by an imported smoothing module,
including the declarations outside the final proof's dependency path. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut count := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if mod.toString.startsWith "Noise.Smooth" then
      for name in data.constNames do
        count := count + 1
        for ax in ← collectAxioms name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{name} depends on {ax}"
  unless count > 0 do throwError "No smoothing declarations found"

/-- info: 'Halfspace.Noise.end_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.end_smooth
