import Noise.RoundSpec

/-! Kernel dependencies of the endpoint selection and rounding inequalities. -/

namespace Halfspace.Noise.Round

/-- info: 'Halfspace.Noise.Round.Inputs.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Inputs.select

/-- info: 'Halfspace.Noise.Round.Data.no_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Data.no_test

/-- info: 'Halfspace.Noise.Round.Data.one_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Data.one_test

/-- info: 'Halfspace.Noise.Round.Data.two_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Data.two_test

/-- info: 'Halfspace.Noise.Round.weighted_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms weighted_sum

/-- info: 'Halfspace.Noise.Round.base_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms base_sum

/-- info: 'Halfspace.Noise.Round.midpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms midpoint

/-- info: 'Halfspace.Noise.Round.Dominated.sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dominated.sum

/-- info: 'Halfspace.Noise.Round.Dominated.negligible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Dominated.negligible

/-- info: 'Halfspace.Noise.Round.match_dep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms match_dep

/-- info: 'Halfspace.Noise.Round.good_approx' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_approx

/-- info: 'Halfspace.Noise.Round.good_continuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms good_continuous

/-- info: 'Halfspace.Noise.Round.end_rounding_of_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms end_rounding_of_cases

end Halfspace.Noise.Round
