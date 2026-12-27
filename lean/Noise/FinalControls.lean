import Noise.FinalChallenge
import Noise.AssembleControls
import Noise.NearMain

/-! Definitional checks and explicit refutations of both perturbations.
The near-one controls already fail for the one-bit function. The regular
controls would imply the refuted compact controls on flat unit normals. -/
namespace Halfspace.Noise
open Real Finset

theorem near_exact : NoiseChallenge.nearOne = NearOneGoal := rfl
theorem full_exact : NoiseChallenge.full = FullGoal := rfl

private lemma bit_failure {r c : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hc : 1 ≤ c / π * arcsin r) :
    ¬ NoiseChallenge.comparison c r (fun _ : Fin 1 => 1) 0 1 := by
  intro h
  let a := fun _ : Fin 1 => (1:ℝ)
  change c / π * arcsin r < stab r (threshold a 0 1) at h
  rw [stab_eq_one_sub_twice r _ (threshold_boolean a 0 1 (Or.inl rfl))] at h
  have ht : |r| ≤ 1 := by rwa [abs_of_pos hr]
  refine (not_lt_of_ge (le_trans (sub_le_self _ (mul_nonneg (by norm_num) ?_)) hc)) h
  apply Ex_nonneg
  intro x
  refine sum_nonneg fun y _ => ?_
  split_ifs
  · exact le_rfl
  · exact flipLaw_nonneg ht x y

theorem reject_near_one : ¬ NoiseChallenge.nearAllowOne := by
  rintro ⟨r₀,_,h₀,h⟩
  apply bit_failure zero_lt_one le_rfl (c := 2) _ (h 1 h₀.le le_rfl 1 _ 0 1 (Or.inl rfl) (by simp))
  rw [arcsin_one]
  field_simp
  norm_num

theorem reject_near_three : ¬ NoiseChallenge.nearThree := by
  rintro ⟨r₀,h₀,h₁,h⟩
  let r := max r₀ (sin (π/3))
  have hp := pi_pos
  have hr : 0 < r := h₀.trans_le (le_max_left _ _)
  have hr' : r < 1 := max_lt h₁ (by nlinarith [sq_sin_pi_div_three])
  refine bit_failure hr hr'.le (c := 3) ?_ (h r (le_max_left _ _) hr' 1 _ 0 1 (Or.inl rfl) (by simp))
  have he : π / 3 ≤ arcsin r := by
    simpa only [arcsin_sin (show -(π/2) ≤ π/3 by linarith) (show π/3 ≤ π/2 by linarith)]
      using arcsin_le_arcsin (le_max_right r₀ (sin (π/3)))
  field_simp
  linarith

theorem reject_full_one : ¬ NoiseChallenge.fullAllowOne := by
  rintro ⟨δ,hδ,h⟩
  exact reject_allow_one fun _ _ hR => ⟨δ,hδ,fun r hr hr' => h r hr (hr'.trans hR)⟩

theorem reject_full_three : ¬ NoiseChallenge.fullThree := by
  rintro ⟨δ,hδ,h⟩
  exact reject_three_over_pi fun _ _ hR => ⟨δ,hδ,fun r hr hr' => h r hr (hr'.trans_lt hR)⟩

end Halfspace.Noise
