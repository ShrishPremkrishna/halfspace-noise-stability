import Noise.EndMask
import Half.SliceMoment

/-! Damping at small frequencies under a tilt and under sparse sampling. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {M c u : ℝ}

theorem end_sine_mass (a : Fin n → ℝ) (hm : 1 / 2 ≤ endMass a (2 * c))
    (hu : |u| * (2 * c) ≤ 1) :
    u ^ 2 / 8 ≤ ∑ i, sin (u * a i) ^ 2 := by
  have e : 1 / 4 ≤ 4 / π ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [pi_lt_four, pi_pos]
  calc
    _ ≤ u ^ 2 / 4 * endMass a (2 * c) := by
      nlinarith [mul_le_mul_of_nonneg_left hm (sq_nonneg u)]
    _ ≤ _ := by
      rw [endMass, sum_filter, mul_sum]
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · have h' : |u * a i| ≤ π / 2 := by
          rw [abs_mul]
          exact ((mul_le_mul_of_nonneg_left h (abs_nonneg u)).trans hu).trans
            (by linarith [pi_gt_three])
        have hs := sin_sq_ge (u * a i)
        rw [dpi_eq h', sq_abs] at hs
        linarith only [hs, mul_le_mul_of_nonneg_right e (sq_nonneg (u * a i))]
      · rw [mul_zero]; exact sq_nonneg _

private theorem end_sinh {v : ℝ} (h : v ^ 2 ≤ M) : sinh v ^ 2 ≤ exp M * v ^ 2 := by
  have h2 := pow_le_pow_left₀ (cosh_pos v).le (cosh_le_exp_half_sq v) 2
  rw [← exp_natCast_mul, show ((2 : ℕ) : ℝ) * (v ^ 2 / 2) = v ^ 2 by push_cast; ring] at h2
  have h3 := abs_exp_sub_one_le' (v ^ 2)
  rw [abs_of_nonneg (sq_nonneg v)] at h3
  linarith only [h2, (le_abs_self _).trans h3, cosh_sq v,
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr h) (sq_nonneg v)]

theorem tilted_damping (a v : Fin n → ℝ) (y : ℝ)
    (hm : 1 / 2 ≤ endMass a (2 * c)) (hv : dot v v ≤ M) (hu : |u| * (2 * c) ≤ 1) :
    Ex (fun x => exp (lin v x) * cos ((lin a x - y) * u)) ≤
      exp (exp M * M / 2) * exp (-(u ^ 2 / 16)) := by
  let Z : ℂ := (∑ x : Cube n, Complex.exp ((lin v x : ℂ) + Complex.I * (u * lin a x : ℝ))) / 2 ^ n
  have h1 : ‖Z‖ ^ 2 ≤ ∏ i, (cos (u * a i) ^ 2 + sinh (v i) ^ 2) := norm_Ex_cexp v a u
  have h2 : ∏ i, (cos (u * a i) ^ 2 + sinh (v i) ^ 2) ≤ exp (exp M * M - u ^ 2 / 8) := by
    have e (i : Fin n) : cos (u * a i) ^ 2 + sinh (v i) ^ 2 ≤
        exp (exp M * v i ^ 2 - sin (u * a i) ^ 2) := by
      linarith only [sin_sq_add_cos_sq (u * a i), end_sinh ((sq_le_dot v i).trans hv),
        add_one_le_exp (exp M * v i ^ 2 - sin (u * a i) ^ 2)]
    refine (prod_le_prod₀ (fun _ _ => by positivity) fun i _ => e i).trans ?_
    rw [← exp_sum, sum_sub_distrib, ← mul_sum, ← dot_self_eq]
    exact exp_le_exp.mpr (sub_le_sub (mul_le_mul_of_nonneg_left hv (exp_pos M).le)
      (end_sine_mass a hm hu))
  have h3 : ‖Z‖ ≤ exp (exp M * M / 2) * exp (-(u ^ 2 / 16)) := by
    refine le_of_sq_le_sq ((h1.trans h2).trans (le_of_eq ?_)) (by positivity)
    rw [← exp_add, ← exp_natCast_mul]; congr 1; push_cast; ring
  have h4 : Ex (fun x => exp (lin v x) * cos ((lin a x - y) * u)) =
      (Complex.exp (-(Complex.I * (y * u : ℝ))) * Z).re := by
    unfold Z
    rw [mul_div_assoc', mul_sum, Ex]
    have : ((2 : ℂ) ^ n) = ((2 ^ n : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.div_ofReal_re, Complex.re_sum]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [← Complex.exp_add, Complex.exp_re]
    simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring_nf
  rw [h4]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul, show -(Complex.I * (y * u : ℝ)) = ((-(y * u) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact h3

theorem sparse_damping (a : Fin n → ℝ) (d y : ℝ) (hd : d ^ 2 ≤ 1 / 2)
    (hm : 1 / 2 ≤ endMass a (2 * c)) (hu : |u| * (2 * c) ≤ 1) :
    sparseMean a d (fun x => cos ((x - y) * u)) ≤ exp (-(d ^ 2 * u ^ 2 / 16)) := by
  have e : sparseMean a d (fun x => cos ((x - y) * u)) =
      cos (-(y * u)) * sparseMean a d (fun x => cos (u * x)) := by
    unfold sparseMean
    rw [mul_sum]
    refine sum_congr rfl fun I _ => ?_
    rw [mul_left_comm (cos _) (maskWeight d I), end_ex_cos]
    refine congrArg (fun r => maskWeight d I * r) ?_
    have hh := Ex_cos (u • maskVec a I) (-(y * u))
    simp only [lin_smul, Pi.smul_apply, smul_eq_mul] at hh
    rw [← hh]
    refine Ex_congr fun x => ?_
    exact congrArg Real.cos (by ring)
  rw [e, sparse_cos]
  have hn (i : Fin n) : 0 ≤ 1 - d ^ 2 * (1 - cos (u * a i)) := by
    nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (u * a i)) (sq_nonneg d)]
  refine (mul_le_of_le_one_left (prod_nonneg fun i _ => hn i) (cos_le_one _)).trans ?_
  have he (i : Fin n) : 1 - d ^ 2 * (1 - cos (u * a i)) ≤
      exp (-(d ^ 2 / 2) * sin (u * a i) ^ 2) := by
    have h : sin (u * a i) ^ 2 ≤ 2 * (1 - cos (u * a i)) := by
      nlinarith [sin_sq_add_cos_sq (u * a i), sq_nonneg (1 - cos (u * a i))]
    linarith only [add_one_le_exp (-(d ^ 2 / 2) * sin (u * a i) ^ 2),
      mul_le_mul_of_nonneg_left h (sq_nonneg d)]
  refine (prod_le_prod₀ (fun i _ => hn i) fun i _ => he i).trans ?_
  rw [← exp_sum, ← mul_sum, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (end_sine_mass a hm hu) (sq_nonneg d)]

end
end Halfspace.Noise
