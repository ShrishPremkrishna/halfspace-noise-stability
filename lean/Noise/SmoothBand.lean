import Noise.SmoothCosine

/-! Compact support by a single sine integral. The pole at frequency zero
is removed by the first absolute moment of the spatial kernel. -/

namespace Halfspace.Noise.Smoothing
open Real MeasureTheory Filter Topology
noncomputable section

theorem k_phase_int (t a : ℝ) : Integrable (fun x => k x * cos (t * x + a)) :=
  k_int.mul_bdd (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun _ => abs_cos_le_one _)

theorem double_sine {t s : ℝ} (ht : 1 / 50 < |t|) (hs : |s| ≤ 1 / 100) (a c : ℝ) :
    (∫ y, k y * sin (t * y + a) * sin (s * (y + c))) = 0 := by
  have h₁ : 1 / 100 < |t - s| := by linarith [abs_sub_abs_le_abs_sub t s]
  have h₂ : 1 / 100 < |t + s| := by
    have := abs_sub_abs_le_abs_sub t (-s)
    rw [abs_neg, sub_neg_eq_add] at this
    linarith
  have eq (y : ℝ) : k y * sin (t * y + a) * sin (s * (y + c)) =
      (k y * cos ((t - s) * y + (a - s * c)) - k y * cos ((t + s) * y + (a + s * c))) / 2 := by
    rw [← mul_sub, show (t - s) * y + (a - s * c) = t * y + a - s * (y + c) by ring,
      show (t + s) * y + (a + s * c) = t * y + a + s * (y + c) by ring,
      ← two_mul_sin_mul_sin]
    ring
  simp only [eq]
  rw [integral_div, integral_sub (k_phase_int _ _) (k_phase_int _ _),
    k_cos_phase _ _ h₁, k_cos_phase _ _ h₂, sub_self, zero_div]

def kernelSine (t a c y s : ℝ) :=
  k y * sin (t * y + a) * (ψ s * sin (s * (y + c)) / s)

theorem kernelSine_zero {t : ℝ} (ht : 1 / 50 < |t|) (a c s : ℝ) :
    (∫ y, kernelSine t a c y s) = 0 := by
  by_cases hs : 1 / 100 ≤ |s|
  · simp [kernelSine, ψ_support s hs]
  have h (y : ℝ) : kernelSine t a c y s =
      (k y * sin (t * y + a) * sin (s * (y + c))) * (ψ s / s) := by
    unfold kernelSine
    ring
  simp only [h, integral_mul_const, double_sine ht (le_of_not_ge hs), zero_mul]

theorem kernelSine_bound (t a c y s : ℝ) :
    |kernelSine t a c y s| ≤ (|y| * |k y| + |c| * |k y|) * |ψ s| := by
  have h : |ψ s * sin (s * (y + c)) / s| ≤ |ψ s| * (|y| + |c|) := by
    by_cases hs : s = 0
    · rw [hs, div_zero, abs_zero]; positivity
    rw [abs_div, abs_mul, div_le_iff₀ (abs_pos.mpr hs)]
    refine (mul_le_mul_of_nonneg_left abs_sin_le_abs (abs_nonneg _)).trans ?_
    rw [abs_mul, mul_left_comm, mul_comm |s|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_add_le _ _)
      (abs_nonneg _)) (abs_nonneg _)
  rw [kernelSine, abs_mul, abs_mul]
  refine (mul_le_mul (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    h (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
  ring

theorem mixed_zero {t : ℝ} (ht : 1 / 50 < |t|) (a c : ℝ) :
    (∫ y, k y * g (y + c) * sin (t * y + a)) = 0 := by
  have h : Integrable (fun y => |y| * |k y| + |c| * |k y|) := by
    simpa only [pow_one, Pi.add_def] using (k_abs_int 1).add (k_int.abs.const_mul |c|)
  have hi : Integrable (Function.uncurry (kernelSine t a c))
      (volume.prod (volume.restrict (Set.Ioi 0))) := by
    refine (h.mul_prod ψ_int.abs).mono' ?_ (Eventually.of_forall fun z =>
      kernelSine_bound t a c z.1 z.2)
    have := k_cont
    have := ψ_cont
    unfold Function.uncurry kernelSine
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have e (y : ℝ) : k y * g (y + c) * sin (t * y + a) =
      2 / π * ∫ s in Set.Ioi (0 : ℝ), kernelSine t a c y s := by
    unfold kernelSine
    rw [g, integral_const_mul]
    ring
  simp only [e, integral_const_mul, integral_integral_swap hi, kernelSine_zero ht,
    integral_zero, mul_zero]

theorem spec_support {b : ℝ} (hb : 0 < b) (v t : ℝ) (ht : 1 / 50 < b * |t|) :
    spec b v t = 0 := by
  have h : 1 / 50 < |b * t| := by rw [abs_mul, abs_of_pos hb]; exact ht
  have ht' : t ≠ 0 := by intro he; rw [he, abs_zero, mul_zero] at ht; norm_num at ht
  apply (mul_eq_zero.mp _).resolve_left ht'
  rw [spec_first hb]
  simp only [show ∀ y : ℝ, t * (b * y + v) = b * t * y + t * v by intro; ring,
    mixed_zero h, mul_zero]

theorem band_of_support {a : ℝ → ℝ} {b : ℝ} (hb : 0 < b) (hc : Continuous a)
    (hs : ∀ t, 1 / 50 < b * |t| → a t = 0) : Band b a := by
  refine ⟨hc, hs, hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(1 / 50 / b)) (b := 1 / 50 / b)) ?_)⟩
  intro t ht
  apply abs_le.mp
  rw [le_div_iff₀ hb, mul_comm]
  exact le_of_not_gt fun h => ht (hs _ h)

theorem spec_band {b : ℝ} (hb : 0 < b) (v : ℝ) : Band b (spec b v) :=
  band_of_support hb (cosine_cont (slice_int hb v)) (spec_support hb v)

theorem slice_bounds : SliceBounds := by
  refine ⟨slice_loss, fun _ hb v => spec_band hb v, fun b hb u v => ?_⟩
  have h := cosine_inverse (slice_even b v) (slice_cont b v) (slice_int hb v)
    (spec_band hb v).int u
  change pair b u v - 1 = synth (spec b v) u at h
  linarith

end
end Halfspace.Noise.Smoothing
