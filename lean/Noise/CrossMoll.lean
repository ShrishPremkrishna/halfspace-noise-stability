import Noise.EndSpec
import Half.Fourier1d

/-! The Gaussian bump convolved with the smooth kernel: compact spectrum, and a small
error with a quadratic weight. -/
namespace Halfspace.Noise.Cross
open Real Filter Topology MeasureTheory
noncomputable section

def g0 (x : ℝ) := exp (-x ^ 2 / 2)
def mol (q : EndCut) (ε x : ℝ) := ∫ y, q.k y * g0 (x - ε * y)
def kc (q : EndCut) (w : ℝ) := ∫ y, q.k y * cos (w * y)
def ks (q : EndCut) (w : ℝ) := ∫ y, q.k y * sin (w * y)

theorem k_pow_int (q : EndCut) (p : ℕ) : Integrable fun x => |q.k x| * |x| ^ p := by
  obtain ⟨A, hA, h⟩ := q.k_tail p
  obtain ⟨B, hB, h'⟩ := q.k_tail (p + 2)
  have hk := q.k_cont
  refine (integrable_inv_one_add_sq.const_mul (A + B)).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_of_nonneg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have := abs_nonneg (q.k x)
  calc _ = |q.k x| * |x| ^ p + |q.k x| * |x| ^ (p + 2) := by rw [← sq_abs x]; ring
    _ ≤ |q.k x| * (1 + |x| ^ p) + |q.k x| * (1 + |x| ^ (p + 2)) := by gcongr <;> linarith
    _ ≤ _ := add_le_add (h x) (h' x)

theorem k_abs_int (q : EndCut) : Integrable fun x => |q.k x| := by simpa using k_pow_int q 0

theorem k_mul_int (q : EndCut) {f : ℝ → ℝ} (hf : Continuous f) (h : ∀ x, |f x| ≤ 1) :
    Integrable fun x => q.k x * f x := by
  have hk := q.k_cont
  refine (k_abs_int q).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (h x)

theorem g0_le (x : ℝ) : |g0 x| ≤ 1 := by
  rw [g0, abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])

theorem g0_cont : Continuous g0 := by unfold g0; fun_prop

theorem g0_deriv (x : ℝ) : HasDerivAt g0 (-x * g0 x) x := by
  have := (((hasDerivAt_pow 2 x).neg).div_const 2).exp
  refine this.congr_deriv ?_
  simp [g0]; ring

theorem g0_slope (x : ℝ) : |(-x * g0 x)| ≤ 8 / (1 + x ^ 2) := by
  rw [le_div_iff₀ (by positivity), abs_mul, abs_neg, g0, abs_of_pos (exp_pos _)]
  have h1 : 1 + x ^ 2 ≤ 4 * exp (x ^ 2 / 4) := by linarith [add_one_le_exp (x ^ 2 / 4)]
  have h2 : |x| ≤ (1 + x ^ 2) / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
  have h3 : exp (x ^ 2 / 4) ^ 2 * exp (-x ^ 2 / 2) = 1 := by
    rw [← exp_natCast_mul, ← exp_add, exp_eq_one_iff]; push_cast; ring
  have h4 := pow_le_pow_left₀ (by positivity) h1 2
  have hE := exp_pos (-x ^ 2 / 2)
  calc _ ≤ (1 + x ^ 2) / 2 * exp (-x ^ 2 / 2) * (1 + x ^ 2) := by gcongr
    _ = (1 + x ^ 2) ^ 2 / 2 * exp (-x ^ 2 / 2) := by ring
    _ ≤ (4 * exp (x ^ 2 / 4)) ^ 2 / 2 * exp (-x ^ 2 / 2) := by gcongr
    _ = 8 * (exp (x ^ 2 / 4) ^ 2 * exp (-x ^ 2 / 2)) := by ring
    _ = _ := by rw [h3, mul_one]

theorem g0_shift (x h : ℝ) : |g0 x - g0 (x - h)| ≤ 16 * (|h| + |h| ^ 3) / (1 + x ^ 2) := by
  have mv := (convex_uIcc (x - h) x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := g0) (C := 16 * (1 + h ^ 2) / (1 + x ^ 2))
    (fun u _ => (g0_deriv u).hasDerivWithinAt) (fun u hu => ?_) Set.left_mem_uIcc Set.right_mem_uIcc
  · rw [norm_eq_abs, norm_eq_abs, sub_sub_cancel] at mv
    refine mv.trans_eq ?_
    rw [← sq_abs h]; ring
  · refine (g0_slope u).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k := Set.abs_sub_right_of_mem_uIcc hu
    rw [sub_sub_cancel] at k
    have k2 : (x - u) ^ 2 ≤ h ^ 2 := sq_le_sq.mpr k
    nlinarith [sq_nonneg (2 * u - x), sq_nonneg (x - 2 * (x - u)), mul_nonneg (sq_nonneg h) (sq_nonneg u)]

theorem mol_error (q : EndCut) : ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ x,
    |g0 x - mol q ε x| ≤ C * ε / (1 + x ^ 2) := by
  have hi := ((k_pow_int q 1).add (k_pow_int q 3)).const_mul 16
  refine ⟨(∫ y, 16 * (|q.k y| * |y| ^ 1 + |q.k y| * |y| ^ 3)) + 1, ?_, fun ε h0 h1 x => ?_⟩
  · have : 0 ≤ ∫ y, 16 * (|q.k y| * |y| ^ 1 + |q.k y| * |y| ^ 3) := integral_nonneg fun _ => by positivity
    linarith
  · have e : g0 x - mol q ε x = ∫ y, q.k y * (g0 x - g0 (x - ε * y)) := by
      simp only [mul_sub]
      rw [integral_sub, integral_mul_const, q.k_mass, one_mul, mol]
      · exact (k_mul_int q (f := fun _ => 1) continuous_const (by simp)).mul_const (g0 x) |>.congr
          (.of_forall fun y => by simp)
      · exact k_mul_int q (g0_cont.comp (by fun_prop)) fun y => g0_le _
    rw [e]
    have := norm_integral_le_of_norm_le (hi.mul_const (ε / (1 + x ^ 2)))
      (f := fun y => q.k y * (g0 x - g0 (x - ε * y))) (.of_forall fun y => ?_)
    · refine this.trans ?_
      rw [integral_mul_const, mul_div_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [Pi.add_apply]; linarith
    · rw [norm_eq_abs, abs_mul]
      have p : |ε * y| ^ 3 ≤ ε * |y| ^ 3 := by
        rw [abs_mul, abs_of_pos h0, mul_pow]
        gcongr
        exact pow_le_of_le_one h0.le h1 (by norm_num)
      calc _ ≤ |q.k y| * (16 * (|ε * y| + |ε * y| ^ 3) / (1 + x ^ 2)) := by gcongr; exact g0_shift _ _
        _ ≤ |q.k y| * (16 * (ε * |y| + ε * |y| ^ 3) / (1 + x ^ 2)) := by
          gcongr; rw [abs_mul, abs_of_pos h0]
        _ = _ := by simp only [Pi.add_apply]; ring

theorem kc_cont (q : EndCut) : Continuous (kc q) := by
  have hk := q.k_cont
  refine continuous_of_dominated (bound := fun y => |q.k y|) (fun w => by fun_prop)
    (fun w => .of_forall fun y => ?_) (k_abs_int q) (.of_forall fun y => by fun_prop)
  rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)

theorem ks_cont (q : EndCut) : Continuous (ks q) := by
  have hk := q.k_cont
  refine continuous_of_dominated (bound := fun y => |q.k y|) (fun w => by fun_prop)
    (fun w => .of_forall fun y => ?_) (k_abs_int q) (.of_forall fun y => by fun_prop)
  rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

theorem kc_zero (q : EndCut) : kc q 0 = 1 := by simp [kc, q.k_mass]

theorem kc_bound (q : EndCut) (w : ℝ) : |kc q w| ≤ ∫ y, |q.k y| :=
  norm_integral_le_of_norm_le (f := fun y => q.k y * cos (w * y)) (k_abs_int q) (.of_forall fun y => by
    rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))

theorem ks_bound (q : EndCut) (w : ℝ) : |ks q w| ≤ ∫ y, |q.k y| :=
  norm_integral_le_of_norm_le (f := fun y => q.k y * sin (w * y)) (k_abs_int q) (.of_forall fun y => by
    rw [norm_eq_abs, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

theorem kc_support (q : EndCut) {w : ℝ} (h : 1 / 100 < |w|) : kc q w = 0 := by
  have s := congrArg Complex.re (q.spectrum w h)
  have hi : Integrable fun x : ℝ => (q.k x : ℂ) * Complex.exp (-(w * x : ℝ) * Complex.I) := by
    have hk := q.k_cont
    refine (k_abs_int q).mono' (by fun_prop) (.of_forall fun x => ?_)
    rw [norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      norm_eq_abs]
  have e := Complex.reCLM.integral_comp_comm hi
  simp only [Complex.reCLM_apply] at e
  rw [← e] at s
  rw [kc, ← Complex.zero_re, ← s]
  refine integral_congr_ae (.of_forall fun x => ?_)
  change _ = Complex.re _
  rw [Complex.re_ofReal_mul, ← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_re, cos_neg]

end
end Halfspace.Noise.Cross
