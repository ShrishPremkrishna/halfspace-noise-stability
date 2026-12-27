import Noise.SmoothKernel

/-! Fourier differentiation at one frequency in a locally constant region kills
every positive moment of the modulated kernel. -/

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology
open scoped FourierTransform SchwartzMap
noncomputable section

def weighted (j : ℕ) (x : ℝ) : ℂ := ↑(x ^ j * k x)

theorem weighted_int (j : ℕ) : Integrable (weighted j) := (k_pow_int j).ofReal

theorem weighted_zero : weighted 0 = (K : ℝ → ℂ) := by
  funext x
  simp only [weighted, pow_zero, one_mul, K_real]

theorem weighted_transform : 𝓕 (weighted 0) = (B : ℝ → ℂ) := by
  rw [weighted_zero, K, ← SchwartzMap.fourier_coe, FourierTransform.fourier_fourierInv_eq]

theorem weighted_deriv (j : ℕ) (w : ℝ) :
    HasDerivAt (𝓕 (weighted j)) ((-2 * π * Complex.I) * 𝓕 (weighted (j+1)) w) w := by
  have hi : Integrable (fun x : ℝ => x • weighted j x) := by
    convert weighted_int (j+1) using 1
    funext x
    simp only [weighted, Complex.real_smul, pow_succ, Complex.ofReal_mul]
    ring
  refine (Real.hasDerivAt_fourier (weighted_int j) hi w).congr_deriv ?_
  rw [fourier_real_eq_integral_exp_smul, fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [weighted, Complex.ofReal_mul, pow_succ, smul_eq_mul]
  ring

theorem locally_zero_succ {w : ℝ} {c : ℂ} {j : ℕ}
    (h : ∀ᶠ t in 𝓝 w, 𝓕 (weighted j) t = c) :
    ∀ᶠ t in 𝓝 w, 𝓕 (weighted (j+1)) t = 0 := by
  filter_upwards [h.eventually_nhds] with t ht
  have hd := (weighted_deriv j t).unique ((hasDerivAt_const t c).congr_of_eventuallyEq ht)
  exact (mul_eq_zero.mp hd).resolve_left (by
    have hp : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    exact mul_ne_zero (mul_ne_zero (by norm_num) hp) Complex.I_ne_zero)

theorem weighted_vanish (j : ℕ) : ∀ᶠ t in 𝓝 (0 : ℝ), 𝓕 (weighted (j+1)) t = 0 := by
  induction j with
  | zero =>
    apply locally_zero_succ (c := 1)
    rw [weighted_transform]
    filter_upwards [bump.eventuallyEq_one] with t ht
    change bump t = 1 at ht
    rw [B_apply, ht, Complex.ofReal_one]
  | succ _ ih => exact locally_zero_succ ih

theorem weighted_origin (j : ℕ) :
    𝓕 (weighted j) 0 = (↑(∫ x : ℝ, x ^ j * k x) : ℂ) := by
  rw [fourier_real_eq_integral_exp_smul, ← integral_complex_ofReal]
  simp [weighted]

theorem k_mass : (∫ x, k x) = 1 := by
  have h := weighted_origin 0
  rw [weighted_transform, B_apply, show bump 0 = 1 from bump.eventuallyEq_one.eq_of_nhds] at h
  simpa using h.symm

theorem k_moment (j : ℕ) : (∫ x : ℝ, x ^ (j+1) * k x) = 0 := by
  have h := (weighted_vanish j).self_of_nhds
  rw [weighted_origin] at h
  exact Complex.ofReal_eq_zero.mp h

theorem angular_eq (f : ℝ → ℂ) (t : ℝ) :
    (∫ x : ℝ, f x * Complex.exp (-(t * x : ℝ) * Complex.I)) = 𝓕 f (t / (2 * π)) := by
  rw [fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show -2 * π * x * (t / (2 * π)) = -(t * x) by field_simp,
    Complex.ofReal_neg, smul_eq_mul, mul_comm]

theorem off_support {t : ℝ} (ht : 1 / 100 < |t|) :
    ∀ᶠ w in 𝓝 (t / (2 * π)), 𝓕 (weighted 0) w = 0 := by
  rw [weighted_transform]
  have h : bump.rOut < |t / (2 * π)| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
    exact (div_lt_div_iff_of_pos_right (by positivity)).2 ht
  filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds h)] with w hw
  rw [B_apply, bump.zero_of_le_dist (by rw [dist_zero_right, norm_eq_abs]; exact le_of_lt hw),
    Complex.ofReal_zero]

theorem spectrum (t : ℝ) (ht : 1 / 100 < |t|) :
    (∫ x : ℝ, (k x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) = 0 := by
  rw [angular_eq]
  rw [show (fun x => (k x : ℂ)) = weighted 0 by funext x; simp [weighted]]
  exact (off_support ht).self_of_nhds

theorem spectrum_first (t : ℝ) (ht : 1 / 100 < |t|) :
    (∫ x : ℝ, (↑(x * k x) : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) = 0 := by
  rw [angular_eq]
  rw [show (fun x => (↑(x * k x) : ℂ)) = weighted 1 by funext x; simp [weighted]]
  exact (locally_zero_succ (off_support ht)).self_of_nhds

end
end Halfspace.Noise.Smoothing
