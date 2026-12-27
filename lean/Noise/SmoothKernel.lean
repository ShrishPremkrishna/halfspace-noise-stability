import Noise.EndSpec

/-! The compact cutoff in cycles and in angular frequency, and its real inverse transform. -/

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section

def bump : ContDiffBump (0 : ℝ) :=
  ⟨1 / 200 / (2 * π), 1 / 100 / (2 * π), by positivity,
    (div_lt_div_iff_of_pos_right (by positivity)).2 (by norm_num)⟩

def ψ (t : ℝ) := bump (t / (2 * π))

theorem ψ_cont : Continuous ψ := bump.continuous.comp (continuous_id.div_const _)

theorem ψ_near : ∀ᶠ t in 𝓝 (0 : ℝ), ψ t = 1 := by
  have h : Tendsto (fun t : ℝ => t / (2 * π)) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id (α := ℝ) (x := 𝓝 0)).div_const (2 * π)
  exact h.eventually bump.eventuallyEq_one

theorem ψ_support (t : ℝ) (ht : 1 / 100 ≤ |t|) : ψ t = 0 := by
  apply bump.zero_of_le_dist
  rw [dist_zero_right, norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * π)]
  exact div_le_div_of_nonneg_right ht (by positivity)

def B : 𝓢(ℝ, ℂ) :=
  (bump.hasCompactSupport.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp bump.contDiff)

theorem B_apply (t : ℝ) : B t = (bump t : ℂ) := rfl

def K : 𝓢(ℝ, ℂ) := 𝓕⁻ B
def k (x : ℝ) := (K x).re

theorem k_cont : Continuous k := K.continuous.re

theorem K_integral (x : ℝ) :
    K x = ∫ t : ℝ, Complex.exp (↑(2 * π * t * x) * Complex.I) * ↑(bump t) := by
  change (𝓕⁻ B : 𝓢(ℝ, ℂ)) x = _
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [B_apply, smul_eq_mul, show -2 * π * t * -x = 2 * π * t * x by ring]

theorem K_integrable (x : ℝ) :
    Integrable (fun t : ℝ => Complex.exp (↑(2 * π * t * x) * Complex.I) * ↑(bump t)) := by
  refine (B.integrable (μ := volume)).norm.mono' ?_ (Eventually.of_forall fun t => ?_)
  · have := bump.continuous
    exact Continuous.aestronglyMeasurable (by fun_prop)
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, B_apply]

theorem K_real (x : ℝ) : (k x : ℂ) = K x := by
  have h : (K x).im = 0 := by
    rw [K_integral]
    have he := integral_im (K_integrable x)
    simp only [RCLike.im_eq_complex_im] at he
    rw [← he]
    let f := fun t : ℝ => (Complex.exp (↑(2 * π * t * x) * Complex.I) * ↑(bump t)).im
    have e : (fun t => f (-t)) = fun t => -f t := by
      funext t
      simp only [f, bump.neg, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re,
        mul_zero, zero_add, Complex.exp_ofReal_mul_I_im, mul_neg, neg_mul, sin_neg]
    have a := integral_neg_eq_self (μ := volume) f
    rw [e, integral_neg] at a
    change (∫ t, f t) = 0
    linarith
  exact Complex.ext rfl (by rw [Complex.ofReal_im, h])

theorem even_integral {f : ℝ → ℝ} (h : ∀ x, f (-x) = f x) :
    (∫ x, f x) = 2 * ∫ x in Set.Ioi (0 : ℝ), f x := by
  rw [← integral_comp_abs]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  rcases abs_choice x with hx | hx <;> simp only [hx, h]

theorem k_cos (x : ℝ) :
    k x = 2 * ∫ t in Set.Ioi (0 : ℝ), bump t * cos (2 * π * t * x) := by
  rw [k, K_integral]
  have he := integral_re (K_integrable x)
  simp only [RCLike.re_eq_complex_re] at he
  rw [← he]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.exp_ofReal_mul_I_re, mul_comm (cos _) (bump _)]
  exact even_integral (fun t => by simp [bump.neg])

theorem k_even (x : ℝ) : k (-x) = k x := by simp [k_cos]

theorem k_tail (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x, |k x| * (1 + |x| ^ j) ≤ C := by
  let a := SchwartzMap.seminorm ℝ 0 0 K
  let b := SchwartzMap.seminorm ℝ j 0 K
  have ha : 0 ≤ a := apply_nonneg _ _
  have hb : 0 ≤ b := apply_nonneg _ _
  refine ⟨a + b + 1, by positivity, fun x => ?_⟩
  have h := K.norm_pow_mul_le_seminorm ℝ j x
  have h' := K.norm_le_seminorm ℝ x
  rw [← K_real, Complex.norm_real, norm_eq_abs, norm_eq_abs] at h
  rw [← K_real, Complex.norm_real, norm_eq_abs] at h'
  unfold a b
  linarith

theorem k_abs_int (j : ℕ) : Integrable (fun x : ℝ => |x| ^ j * |k x|) := by
  simpa only [← K_real, Complex.norm_real, norm_eq_abs] using K.integrable_pow_mul volume j

theorem k_int : Integrable k := K.integrable.re

theorem k_pow_int (j : ℕ) : Integrable (fun x : ℝ => x ^ j * k x) := by
  refine (k_abs_int j).mono' ((continuous_id.pow j).mul k_cont).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by simp [norm_eq_abs]

end
end Halfspace.Noise.Smoothing
