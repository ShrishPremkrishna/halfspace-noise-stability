import Noise.Final
import Noise.FinalControls

/-! Verify the independent statements by conversion, then audit the declarations. -/
theorem NoiseChallenge.verifiedNearOne : NoiseChallenge.nearOne :=
  Halfspace.Noise.noise_near_one

theorem NoiseChallenge.verifiedFull : NoiseChallenge.full :=
  Halfspace.Noise.regular_noise

/-- info: 'Halfspace.Noise.end_rounding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.end_rounding

/-- info: 'Halfspace.Noise.noise_near_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.noise_near_one

/-- info: 'Halfspace.Noise.regular_noise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.regular_noise

/-- info: 'Halfspace.Noise.reject_near_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.reject_near_one

/-- info: 'Halfspace.Noise.reject_near_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.reject_near_three

/-- info: 'Halfspace.Noise.reject_full_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.reject_full_one

/-- info: 'Halfspace.Noise.reject_full_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.reject_full_three

/-- info: 'NoiseChallenge.verifiedNearOne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoiseChallenge.verifiedNearOne

/-- info: 'NoiseChallenge.verifiedFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NoiseChallenge.verifiedFull
