import Challenge
import Noise.KernelProbability

/-! The Mathlib-only statement is definitionally equal to the actual target.
Each deliberately perturbed statement is false, even on flat unit normals. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section

theorem challenge_exact : NoiseChallenge.compact = CompactGoal := rfl

private lemma flat_unit {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (a : Fin n → ℝ), (∑ i, a i ^ 2) = 1 ∧ (∀ i, |a i| ≤ δ) := by
  obtain ⟨n, hn⟩ := exists_nat_gt (δ⁻¹ ^ 2)
  have hn0 : 0 < (n : ℝ) := (sq_nonneg _).trans_lt hn
  have ht := sqrt_pos.mpr hn0
  refine ⟨n, fun _ => (√(n:ℝ))⁻¹, ?_, fun i => ?_⟩
  · simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, inv_pow, sq_sqrt hn0.le]
    exact mul_inv_cancel₀ hn0.ne'
  · rw [abs_of_pos (by positivity), inv_le_comm₀ ht hδ]
    exact (le_sqrt (by positivity) hn0.le).mpr hn.le

private lemma control_failure {upper : ℝ → Prop} {r c : ℝ}
    (hr : 0 < r) (hr' : r ≤ 1) (hu : upper r) (hc : 1 ≤ c / π * arcsin r) :
    ¬ NoiseChallenge.statement upper c := by
  intro h
  obtain ⟨δ,hδ,h⟩ := h r hr hu
  obtain ⟨n,a,ha,hb⟩ := flat_unit hδ
  have e : c / π * arcsin r < stab r (threshold a 0 1) := h r hr le_rfl n a 0 1 (Or.inl rfl) ha hb
  rw [stab_eq_one_sub_twice r _ (threshold_boolean a 0 1 (Or.inl rfl))] at e
  have ht : |r| ≤ 1 := by rwa [abs_of_pos hr]
  refine (not_lt_of_ge (le_trans (sub_le_self _ (mul_nonneg (by norm_num) ?_)) hc)) e
  apply Ex_nonneg
  intro x
  refine sum_nonneg fun y _ => ?_
  split_ifs
  · exact le_rfl
  · exact flipLaw_nonneg ht x y

theorem reject_allow_one : ¬ NoiseChallenge.allowOne := by
  refine control_failure (r := 1) zero_lt_one le_rfl le_rfl ?_
  rw [arcsin_one]
  field_simp
  norm_num

theorem reject_three_over_pi : ¬ NoiseChallenge.threeOverPi := by
  have hp := pi_pos
  have hs : 0 < sin (π/3) := sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have ht : sin (π/3) < 1 := by nlinarith [sq_sin_pi_div_three]
  refine control_failure hs ht.le ht ?_
  rw [arcsin_sin (by linarith) (by linarith)]
  field_simp
  norm_num

end
end Halfspace.Noise
