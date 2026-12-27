import Noise.FinalCheck
import Noise.KernelProbability

/-! The two comparisons for independent bit flips. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section

/-- Probability that a uniform input changes the value of f after each
bit is flipped independently with probability ε. -/
def changeProbability {n : ℕ} (ε : ℝ) (f : Cube n → ℝ) : ℝ :=
  Ex fun x => ∑ y : Cube n, if f x = f y then 0 else
    ∏ i, if x i = y i then 1 - ε else ε

private theorem change_lt {n : ℕ} {a : Fin n → ℝ} {s b ε : ℝ}
    (hb : b = 1 ∨ b = -1)
    (h : 2 / π * arcsin (1 - 2 * ε) < stab (1 - 2 * ε) (threshold a s b)) :
    changeProbability ε (threshold a s b) < 1 / π * arccos (1 - 2 * ε) := by
  have law (x y : Cube n) : flipLaw (1 - 2 * ε) x y =
      ∏ i, if x i = y i then 1 - ε else ε := by
    unfold flipLaw
    apply prod_congr rfl
    intro i _
    split <;> ring
  have eqn : stab (1 - 2 * ε) (threshold a s b) =
      1 - 2 * changeProbability ε (threshold a s b) := by
    rw [stab_eq_one_sub_twice _ _ (threshold_boolean a s b hb)]
    simp only [law, changeProbability]
  have identity (r : ℝ) : 1 - 2 / π * arcsin r = 2 * (1 / π * arccos r) := by
    rw [arccos_eq_pi_div_two_sub_arcsin]
    field_simp
  rw [eqn] at h
  linarith only [identity (1 - 2 * ε), h]

theorem flip_near_one :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ < 1 / 2 ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
        (∑ i, a i ^ 2) = 1 →
        changeProbability ε (threshold a s b) < 1 / π * arccos (1 - 2 * ε) := by
  obtain ⟨r₀, hpos, hlt, win⟩ := noise_near_one
  refine ⟨(1 - r₀) / 2, by linarith, by linarith, ?_⟩
  intro ε hε hsmall n a s b hb ha
  exact change_lt hb (win (1 - 2 * ε) (by linarith) (by linarith) n a s b hb ha)

theorem flip_regular :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      ∀ (n : ℕ) (a : Fin n → ℝ) (s b : ℝ), b = 1 ∨ b = -1 →
        (∑ i, a i ^ 2) = 1 → (∀ i, |a i| ≤ δ) →
        changeProbability ε (threshold a s b) < 1 / π * arccos (1 - 2 * ε) := by
  obtain ⟨δ, hδ, win⟩ := regular_noise
  refine ⟨δ, hδ, ?_⟩
  intro ε hε hsmall n a s b hb ha hmax
  exact change_lt hb (win (1 - 2 * ε) (by linarith) (by linarith) n a s b hb ha hmax)

end
end Halfspace.Noise

/-- info: 'Halfspace.Noise.flip_near_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.flip_near_one

/-- info: 'Halfspace.Noise.flip_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Halfspace.Noise.flip_regular
