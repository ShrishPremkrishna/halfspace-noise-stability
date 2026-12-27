import Noise.SmoothWing

/-! Real angular inversion and the effect of a phase shift. -/

namespace Halfspace.Noise.Smoothing
open Real MeasureTheory Filter Topology
open scoped FourierTransform
noncomputable section

variable {f : ℝ → ℝ}

theorem cosine_cont (hi : Integrable f) : Continuous (cosine f) := by
  refine continuous_of_dominated (F := fun t x => f x * cos (t * x))
    (fun t => (mul_cos_int hi t).aestronglyMeasurable) ?_ hi.abs ?_
  · exact fun t => Eventually.of_forall fun x => by
      rw [norm_eq_abs, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  · exact Eventually.of_forall (fun x => by fun_prop)

theorem cosine_le (hi : Integrable f) (t : ℝ) : |cosine f t| ≤ ∫ x, |f x| := by
  refine abs_integral_le_integral_abs.trans (integral_mono (mul_cos_int hi t).abs hi.abs ?_)
  intro x
  dsimp only
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem cosine_even (f : ℝ → ℝ) (t : ℝ) : cosine f (-t) = cosine f t := by
  simp only [cosine, neg_mul, cos_neg]

theorem sine_zero (he : ∀ x, f (-x) = f x) (t : ℝ) : (∫ x, f x * sin (t * x)) = 0 := by
  have h := integral_neg_eq_self (μ := volume) (fun x => f x * sin (t * x))
  simp only [he, mul_neg, sin_neg, integral_neg] at h
  linarith

theorem cosine_phase (he : ∀ x, f (-x) = f x) (hi : Integrable f) (t a : ℝ) :
    (∫ x, f x * cos (t * x + a)) = cosine f t * cos a := by
  simp only [cos_add, mul_sub, ← mul_assoc]
  rw [integral_sub ((mul_cos_int hi t).mul_const _) ((mul_sin_int hi t).mul_const _),
    integral_mul_const, integral_mul_const, sine_zero he, zero_mul, sub_zero]
  rfl

theorem cosine_angular (he : ∀ x, f (-x) = f x) (hi : Integrable f) (t : ℝ) :
    (∫ x, (f x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I)) = ↑(cosine f t) := by
  have h (x : ℝ) : (f x : ℂ) * Complex.exp (-(t * x : ℝ) * Complex.I) =
      ↑(f x * cos (t * x)) - ↑(f x * sin (t * x)) * Complex.I := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, cos_neg, sin_neg]
    push_cast
    ring
  simp only [h]
  have h₁ : Integrable (fun x => (↑(f x * cos (t * x)) : ℂ)) := (mul_cos_int hi t).ofReal
  have h₂ : Integrable (fun x => (↑(f x * sin (t * x)) : ℂ)) := (mul_sin_int hi t).ofReal
  rw [integral_sub h₁ (h₂.mul_const Complex.I),
    integral_mul_const, integral_complex_ofReal, integral_complex_ofReal, sine_zero he,
    Complex.ofReal_zero, zero_mul, sub_zero]
  rfl

theorem cosine_fourier (he : ∀ x, f (-x) = f x) (hi : Integrable f) (w : ℝ) :
    𝓕 (fun x => (f x : ℂ)) w = ↑(cosine f (2 * π * w)) := by
  rw [← cosine_angular he hi, angular_eq, mul_div_cancel_left₀ _ (by positivity : 2 * π ≠ 0)]

theorem cosine_inverse (he : ∀ x, f (-x) = f x) (hc : Continuous f) (hi : Integrable f)
    (ht : Integrable (cosine f)) (x : ℝ) : f x = synth (cosine f) x := by
  let a (t : ℝ) := cosine f (2 * π * t)
  have ha : Integrable a := ht.comp_mul_left' (by positivity : 2 * π ≠ 0)
  have hae : ∀ t, a (-t) = a t := fun t => by simp only [a, mul_neg, cosine_even]
  have e : 𝓕 (fun x => (f x : ℂ)) = fun t => (a t : ℂ) := funext (cosine_fourier he hi)
  have hfc : Continuous (fun x => (f x : ℂ)) := Complex.continuous_ofReal.comp hc
  have hfi : Integrable (fun x => (f x : ℂ)) := hi.ofReal
  have hft : Integrable (𝓕 (fun x => (f x : ℂ))) := by rw [e]; exact ha.ofReal
  have h := congrFun (hfc.fourierInv_fourier_eq hfi hft) x
  rw [e, fourierInv_eq_fourier_neg, cosine_fourier hae ha] at h
  have h' := (Complex.ofReal_injective h).symm
  rw [h', cosine, synth]
  have z := Measure.integral_comp_mul_left (fun t => cosine f t * cos (t * x)) (2 * π)
  rw [abs_of_pos (by positivity : 0 < (2 * π)⁻¹), smul_eq_mul,
    even_integral (f := fun t => cosine f t * cos (t * x))
      (fun t => by rw [cosine_even, neg_mul, cos_neg])] at z
  have eq (t : ℝ) : a t * cos (2 * π * -x * t) = cosine f (2 * π * t) * cos (2 * π * t * x) := by
    unfold a
    rw [show 2 * π * -x * t = -(2 * π * t * x) by ring, cos_neg]
  simp only [eq, z]
  ring

theorem k_cos_phase (t a : ℝ) (ht : 1 / 100 < |t|) :
    (∫ x, k x * cos (t * x + a)) = 0 := by
  have h := spectrum t ht
  rw [cosine_angular k_even k_int] at h
  rw [cosine_phase k_even k_int, Complex.ofReal_eq_zero.mp h, zero_mul]

end
end Halfspace.Noise.Smoothing
