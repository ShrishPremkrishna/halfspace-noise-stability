import Noise.ResampleIntegrate

/-! Conditional replacement in the compact range. Both bounds are uniform
in the affine shift and retain an explicit factor of the correlation. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {t s C R m : ℝ}

/-- The error on moving the two correction terms of (3.2) to the left. -/
def replacementError (r a : ℝ) (u : Fin n → ℝ) (x : Cube n) :=
  T (√r) (fun y => H (√r) a (lin u y)) x - H r a (lin u x) +
  (1-r)/(3*r) * Z u x * iteratedDeriv 3 (H r a) (lin u x) +
  (1-r)*(1-3*r)/(12*r^2) * mass4 u * iteratedDeriv 4 (H r a) (lin u x)

theorem replacementError_eq (ht : 0 < t) (a : ℝ) (u : Fin n → ℝ) (x : Cube n) :
    replacementError (t^2) a u x =
      mix 0 t a u x 1 - mix 0 t a u x 0 +
      (t * (1-t^2) * Z u x)/3 * mix 3 t a u x 0 +
      ((1-t^2) * (1-3*t^2) * mass4 u / 3)/4 * mix 4 t a u x 0 := by
  rw [replacementError, sqrt_sq ht.le, mix_one, mix_zero, mix_zero_deriv 3 ht, mix_zero_deriv 4 ht]
  field_simp
  ring

theorem replacement_pointwise (hc : 0 < C) (ht : 0 < t) (ht' : t^2 < 1) (h : HeatBound t C)
    (a : ℝ) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hm0 : 0 ≤ m)
    (hm : ∀ i, |u i| ≤ m) (x : Cube n) :
    |replacementError (t^2) a u x| ≤
      46 * (C * t^2) * (m * mass4 u) +
      |Z u x| * (10 * (C * t^2) * √(mass4 u)) +
      mass4 u * (10 * (C * t^2) * √(mass4 u)) := by
  rw [replacementError_eq ht]
  refine (mix_expansion hc ht.le ht' h a u hu hm x).trans ?_
  have ht1 : t ≤ 1 := by nlinarith
  have ht2 : |t| ≤ 1 := by rwa [abs_of_pos ht]
  obtain ⟨h1,h2⟩ := tilt_bounds ht2
  have hb := mass4_nonneg u
  have hZ : |t * (1-t^2) * Z u x| ≤ |Z u x| := by
    rw [abs_mul, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left (abs_nonneg _) ht2).trans h1)
  have hB : |(1-t^2) * (1-3*t^2) * mass4 u / 3| ≤ mass4 u := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hb, abs_of_pos (by norm_num : (0:ℝ) < 3)]
    calc
      _ ≤ 1 * 2 * mass4 u / 3 := by gcongr
      _ ≤ _ := by linarith
  have h5 : t^5 ≤ t^2 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  have h6 : t^6 ≤ t^2 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  have h7 : t^7 ≤ t^2 := pow_le_pow_of_le_one ht.le ht1 (by decide)
  gcongr

theorem replacement_mean (hc : 0 < C) (ht : 0 < t) (ht' : t^2 < 1) (h : HeatBound t C)
    (a : ℝ) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hm0 : 0 ≤ m) (hm : ∀ i, |u i| ≤ m) :
    Ex (fun x => |replacementError (t^2) a u x|) ≤ 66 * C * t^2 * m * mass4 u := by
  refine (Ex_mono (replacement_pointwise hc ht ht' h a u hu hm0 hm)).trans ?_
  rw [Ex_add, Ex_add, Ex_const, Ex_const, Ex_mul_right]
  have hb := mass4_nonneg u
  have hs : √(mass4 u) ≤ m := sqrt_le_iff.mpr ⟨hm0, X.fourth_le u hu hm⟩
  calc
    _ ≤ 46 * (C * t^2) * (m * mass4 u) +
        (m * √(mass4 u)) * (10 * (C * t^2) * √(mass4 u)) +
        mass4 u * (10 * (C * t^2) * m) := by
          have hz := Ex_abs_Z u hm0 hm
          gcongr
    _ = _ := by
      linear_combination 10 * C * t^2 * m * sq_sqrt hb

/-- Equation (3.2) with an arbitrary shift and a constant independent of the dimension.
Take a = 0 in the homogeneous argument. -/
theorem conditional_replacement (hR : 0 < R) (hR' : R < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ R → ∀ (n : ℕ) (u : Fin n → ℝ),
      (∑ i, u i ^ 2) = 1 → ∀ m : ℝ, 0 ≤ m → (∀ i, |u i| ≤ m) →
      ∀ a : ℝ, Ex (fun x => |replacementError r a u x|) ≤ C * r * m * mass4 u := by
  obtain ⟨D, hD, h⟩ := heat_bounds hR hR'
  refine ⟨66 * D, by positivity, fun r hr hr' n u hu m hm0 hm a => ?_⟩
  have h1 : (√r)^2 ≤ R := by rwa [sq_sqrt hr.le]
  simpa only [sq_sqrt hr.le] using replacement_mean hD (sqrt_pos.mpr hr)
    (h1.trans_lt hR') (h _ (sqrt_nonneg _) h1) a u hu hm0 hm

/-- The uniform pointwise comparison for the large-threshold argument. -/
theorem conditional_short (hR : 0 < R) (hR' : R < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 ≤ r → r ≤ R → ∀ (n : ℕ) (u : Fin n → ℝ),
      (∑ i, u i ^ 2) = 1 → ∀ (a : ℝ) (x : Cube n),
      |T (√r) (fun y => H (√r) a (lin u y)) x - H r a (lin u x)| ≤ C * r * √(mass4 u) := by
  obtain ⟨D, hD, h⟩ := heat_bounds hR hR'
  refine ⟨10 * D, by positivity, fun r hr hr' n u hu a x => ?_⟩
  have h1 : (√r)^2 ≤ R := by rwa [sq_sqrt hr]
  have h2 : √r ≤ 1 := by nlinarith [sqrt_nonneg r]
  have h3 : (√r)^3 ≤ r := by
    rw [pow_succ, sq_sqrt hr]
    exact mul_le_of_le_one_right hr h2
  have e := mix_short hD (sqrt_nonneg r) (h1.trans_lt hR') (h _ (sqrt_nonneg _) h1)
    0 (by decide) a u hu x (s := 1) (by simp)
  rw [mix_one, mix_zero, sq_sqrt hr] at e
  exact e.trans (mul_le_mul_of_nonneg_right (by rw [mul_assoc]; gcongr) (sqrt_nonneg _))

end
end Halfspace.Noise
