import Noise.ResampleBit
import Noise.RotateMoments

/-! Conditional Taylor identities, first on a single edge and then summed.
The function f is the first derivative of the test, l the fifth. -/

namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {f g j k l : ℝ → ℝ} {t s M : ℝ}

theorem resample_short (ht : |t| ≤ 1) (hs : |s| ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (j y) y)
    (hj : ∀ y, |j y| ≤ M) (u : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    |T t (fun y => Y t u x i y * f (s * W₀ t u x y)) x -
      s * variance (t * sg (x i)) (u i) * T t (fun y => g (s * W₀ t u x y)) x| ≤
      10 * M * |u i|^3 := by
  rw [← T_mul, ← T_sub]
  refine T_centered_bound ht u x i
    (fun z d => d * f (s*z) - s * variance (t * sg (x i)) (u i) * g (s*z)) ?_
  intro w
  simp only [mul_add]
  exact bit_short (by rwa [tilt_abs]) hs hM hf hg hj (u i) (s*w)

theorem resample_long (ht : |t| ≤ 1) (hs : |s| ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (j y) y)
    (hj : ∀ y, HasDerivAt j (k y) y) (hk : ∀ y, HasDerivAt k (l y) y)
    (hl : ∀ y, |l y| ≤ M) (u : Fin n → ℝ) (x : Cube n) (i : Fin n) :
    |T t (fun y => Y t u x i y * f (s * W₀ t u x y)) x -
      s * variance (t * sg (x i)) (u i) * T t (fun y => g (s * W₀ t u x y)) x -
      s^2 * skew (t * sg (x i)) (u i) / 2 * T t (fun y => j (s * W₀ t u x y)) x -
      s^3 * cumulant (t * sg (x i)) (u i) / 6 * T t (fun y => k (s * W₀ t u x y)) x| ≤
      46 * M * |u i|^5 := by
  simp only [← T_mul, ← T_sub]
  refine T_centered_bound ht u x i (fun z d =>
    d * f (s*z) - s * variance (t * sg (x i)) (u i) * g (s*z) -
    s^2 * skew (t * sg (x i)) (u i) / 2 * j (s*z) -
    s^3 * cumulant (t * sg (x i)) (u i) / 6 * k (s*z)) ?_
  intro w
  simp only [mul_add]
  exact bit_long (by rwa [tilt_abs]) hs hM hf hg hj hk hl (u i) (s*w)

theorem sum_abs_cube (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) :
    ∑ i, |u i| ^ 3 ≤ √(mass4 u) := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n)) (fun i => |u i|) (fun i => |u i| ^ 2)
  have e (x : ℝ) : |x| * x ^ 2 = |x| ^ 3 := by rw [pow_succ' |x| 2, sq_abs]
  simp only [sq_abs, e, ← pow_mul, show 2*2=4 from rfl, hu, one_mul] at h
  apply le_of_sq_le_sq _ (sqrt_nonneg _)
  rw [sq_sqrt (mass4_nonneg _)]
  exact h

theorem sum_abs_fifth (u : Fin n → ℝ) {m : ℝ} (hm : ∀ i, |u i| ≤ m) :
    ∑ i, |u i| ^ 5 ≤ m * mass4 u := by
  rw [mass4, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [pow_succ', show |u i| ^ 4 = u i ^ 4 by rw [show 4=2*2 from rfl, pow_mul, pow_mul, sq_abs]]
  exact mul_le_mul_of_nonneg_right (hm i) (by positivity)

private theorem sum_Y (u : Fin n → ℝ) (x : Cube n) (f : ℝ → ℝ) (t s : ℝ) :
    ∑ i, T t (fun y => Y t u x i y * f (s * W₀ t u x y)) x =
      T t (fun y => W₀ t u x y * f (s * W₀ t u x y)) x := by
  rw [← T_sum t univ (fun i y => Y t u x i y * f (s * W₀ t u x y))]
  simp only [← sum_mul, ← W₀_eq]

theorem resample_sum_short (ht : |t| ≤ 1) (hs : |s| ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (j y) y)
    (hj : ∀ y, |j y| ≤ M) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (x : Cube n) :
    |T t (fun y => W₀ t u x y * f (s * W₀ t u x y)) x -
      s * (1-t^2) * T t (fun y => g (s * W₀ t u x y)) x| ≤ 10 * M * √(mass4 u) := by
  have h := (abs_sum_le_sum_abs _ univ).trans
    (sum_le_sum fun i _ => resample_short ht hs hM hf hg hj u x i)
  rw [sum_sub_distrib, sum_Y, ← sum_mul, ← mul_sum] at h
  simp only [variance_tilt, ← mul_sum, hu, mul_one] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sum_abs_cube u hu) (by positivity))

theorem resample_sum_long (ht : |t| ≤ 1) (hs : |s| ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (j y) y)
    (hj : ∀ y, HasDerivAt j (k y) y) (hk : ∀ y, HasDerivAt k (l y) y)
    (hl : ∀ y, |l y| ≤ M) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    {m : ℝ} (hm : ∀ i, |u i| ≤ m) (x : Cube n) :
    |T t (fun y => W₀ t u x y * f (s * W₀ t u x y)) x -
      s * (1-t^2) * T t (fun y => g (s * W₀ t u x y)) x +
      s^2 * (t * (1-t^2) * Z u x) * T t (fun y => j (s * W₀ t u x y)) x +
      s^3 * ((1-t^2) * (1-3*t^2) * mass4 u / 3) * T t (fun y => k (s * W₀ t u x y)) x| ≤
      46 * M * (m * mass4 u) := by
  have h := (abs_sum_le_sum_abs _ univ).trans
    (sum_le_sum fun i _ => resample_long ht hs hM hf hg hj hk hl u x i)
  have e : ∑ i, skew (t * sg (x i)) (u i) = -2*t*(1-t^2)*Z u x := by
    simp only [skew_tilt, Z, lin, mul_sum, mul_assoc]
  have e' : ∑ i, cumulant (t * sg (x i)) (u i) = -2*(1-t^2)*(1-3*t^2)*mass4 u := by
    simp only [cumulant_tilt, mass4, mul_sum]
  simp only [sum_sub_distrib, sum_Y, ← sum_mul, ← sum_div, ← mul_sum,
    e, e', variance_tilt, hu, mul_one] at h
  refine le_trans ?_ (h.trans (mul_le_mul_of_nonneg_left (sum_abs_fifth u hm) (by positivity)))
  exact le_of_eq (congrArg abs (by ring))

end
end Halfspace.Noise
