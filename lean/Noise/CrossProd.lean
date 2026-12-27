import Noise.CrossChar

/-! The noise operator on cosines and sines of a linear form: exact modulus and phase,
and their distance from the Gaussian factor. -/
namespace Halfspace.Noise.Cross
open Real Finset
noncomputable section
variable {n : ℕ}

def modP (a : Fin n → ℝ) (e t : ℝ) := ∏ i, modF e (t * a i)
def angV (a : Fin n → ℝ) (e t : ℝ) (i : Fin n) := angF e (t * a i)

private theorem factor {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (y : ℝ) (b : Bool) :
    ((1 + (1 - 2 * e : ℝ) * (sg b : ℂ) * (sg true : ℂ)) * Complex.exp ((y * sg true : ℝ) * Complex.I) +
      (1 + (1 - 2 * e : ℝ) * (sg b : ℂ) * (sg false : ℂ)) * Complex.exp ((y * sg false : ℝ) * Complex.I)) / 2 =
      (modF e y : ℂ) * Complex.exp ((angF e y * sg b : ℝ) * Complex.I) := by
  obtain ⟨hc, hs⟩ := mod_ang h0 h1 y
  have hc' := congrArg (fun r : ℝ => (r : ℂ)) hc
  have hs' := congrArg (fun r : ℝ => (r : ℂ)) hs
  simp only [Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_sin] at hc' hs'
  cases b <;> simp only [sg, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg,
    Complex.sin_neg]
  · linear_combination -hc' + Complex.I * hs'
  · linear_combination -hc' - Complex.I * hs'

theorem T_cexp (a : Fin n → ℝ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (t : ℝ) (x : Cube n) :
    (∑ y : Cube n, (kernel (1 - 2 * e) x y : ℂ) * Complex.exp ((t * lin a y : ℝ) * Complex.I)) / 2 ^ n =
      (modP a e t : ℂ) * Complex.exp ((lin (angV a e t) x : ℝ) * Complex.I) := by
  have h := sum_prod (R := ℂ) (n := n) fun i b =>
    (1 + (1 - 2 * e : ℝ) * (sg (x i) : ℂ) * (sg b : ℂ)) *
      Complex.exp ((t * a i * sg b : ℝ) * Complex.I)
  simp only [factor h0 h1, prod_mul_distrib, ← Complex.exp_sum, ← sum_mul] at h
  convert h using 2
  · refine sum_congr rfl fun y _ => ?_
    congr 2
    · simp only [kernel]; push_cast; rfl
    · simp only [lin, mul_sum]; push_cast; simp only [mul_assoc]
  · simp only [modP]; push_cast; rfl
  · simp only [lin, angV]; push_cast; rfl

theorem T_cos (a : Fin n → ℝ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (t : ℝ) (x : Cube n) :
    T (1 - 2 * e) (fun y => cos (t * lin a y)) x = modP a e t * cos (lin (angV a e t) x) := by
  have h := congrArg Complex.re (T_cexp a h0 h1 t x)
  rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.re_sum] at h
  simpa only [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, T, Ex] using h

theorem T_sin (a : Fin n → ℝ) {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (t : ℝ) (x : Cube n) :
    T (1 - 2 * e) (fun y => sin (t * lin a y)) x = modP a e t * sin (lin (angV a e t) x) := by
  have h := congrArg Complex.im (T_cexp a h0 h1 t x)
  rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_im, Complex.im_sum] at h
  simpa only [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, T, Ex] using h

variable {a : Fin n → ℝ} {d e t : ℝ}

private theorem loss_term (hd : 0 < d) (u : ℝ) :
    d ^ 2 * min ((t * u) ^ 2) ((t * u) ^ 4) ≤
      ((d * t) ^ 2 + (d * t) ^ 4) * (u ^ 2 * min 1 (u ^ 2 / d ^ 2)) := by
  rcases le_total 1 (u ^ 2 / d ^ 2) with h | h
  · rw [min_eq_left h]
    calc _ ≤ d ^ 2 * (t * u) ^ 2 := by gcongr; exact min_le_left _ _
      _ = (d * t) ^ 2 * (u ^ 2 * 1) := by ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ (d * t) ^ 4 by positivity]
  · rw [min_eq_right h]
    calc _ ≤ d ^ 2 * (t * u) ^ 4 := by gcongr; exact min_le_right _ _
      _ = (d * t) ^ 4 * (u ^ 2 * (u ^ 2 / d ^ 2)) := by field_simp
      _ ≤ _ := by gcongr; linarith [show 0 ≤ (d * t) ^ 2 by positivity]

theorem modP_nonneg : 0 ≤ modP a e t := prod_nonneg fun _ _ => sqrt_nonneg _

theorem prodM_le_one (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) : ∏ i, modM e (t * a i) ≤ 1 := by
  refine prod_le_one₀ (fun i _ => (exp_pos _).le) fun i _ => exp_le_one_iff.mpr ?_
  have : 0 ≤ 1 - e := by linarith
  exact neg_nonpos.mpr (by positivity)

theorem prodG (ha : ∑ i, a i ^ 2 = 1) :
    ∏ i, modG e (t * a i) = exp (-(2 * e * (1 - e) * t ^ 2)) := by
  simp only [modG]
  rw [← exp_sum]
  congr 1
  rw [sum_neg_distrib, ← mul_sum]
  simp only [mul_pow, ← mul_sum, ha, mul_one]

/-- The modulus against its Gaussian value. -/
theorem modP_error (ha : ∑ i, a i ^ 2 = 1) (hd : 0 < d) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (he : e ≤ d ^ 2) :
    |modP a e t - exp (-(2 * e * (1 - e) * t ^ 2))| ≤
      4 * (((d * t) ^ 2 + (d * t) ^ 4) * endLoss a d) * ∏ i, modM e (t * a i) := by
  rw [← prodG ha]
  refine (prod_rel univ _ _ _ (fun i => 4 * e * min ((t * a i) ^ 2) ((t * a i) ^ 4))
    (fun i => sqrt_nonneg _) (fun i => (exp_pos _).le) (fun i => (mod_error h0 h1 _).1)
    (fun i => (mod_error h0 h1 _).2.1) fun i => (mod_error h0 h1 _).2.2).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => (exp_pos _).le)
  rw [endLoss, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have k : 0 ≤ min ((t * a i) ^ 2) ((t * a i) ^ 4) := le_min (by positivity) (by positivity)
  linarith [loss_term (t := t) hd (a i), mul_le_mul_of_nonneg_right he k]

/-- The difference of the phase vector from its linear value. -/
def angW (a : Fin n → ℝ) (e t : ℝ) (i : Fin n) := angF e (t * a i) - (1 - 2 * e) * (t * a i)

theorem lin_angV (x : Cube n) :
    lin (angV a e t) x = (1 - 2 * e) * (t * lin a x) + lin (angW a e t) x := by
  simp only [lin, mul_sum, ← sum_add_distrib, angV, angW]
  exact sum_congr rfl fun i _ => by ring

theorem angW_sq (hd : 0 < d) (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (he : e ≤ d ^ 2) :
    dot (angW a e t) (angW a e t) ≤ 64 * (((d * t) ^ 2 + (d * t) ^ 6) * (d ^ 2 * endLoss a d)) := by
  rw [dot_self_eq, endLoss, mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h := ang_error h0 h1 (t * a i)
  set y := t * a i with hy
  have hm : 0 ≤ min 1 (y ^ 2) := le_min zero_le_one (sq_nonneg _)
  have h2 : angW a e t i ^ 2 ≤ 64 * (d ^ 4 * (min 1 (y ^ 2) ^ 2 * y ^ 2)) := by
    rw [angW, ← sq_abs]
    calc _ ≤ (8 * e * min 1 (y ^ 2) * |y|) ^ 2 := by gcongr
      _ ≤ (8 * d ^ 2 * min 1 (y ^ 2) * |y|) ^ 2 := by gcongr
      _ = _ := by rw [mul_pow, sq_abs]; ring
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rcases le_total 1 (a i ^ 2 / d ^ 2) with k | k
  · rw [min_eq_left k]
    calc _ ≤ d ^ 4 * (1 ^ 2 * y ^ 2) := by gcongr; exact min_le_left _ _
      _ = (d * t) ^ 2 * (d ^ 2 * (a i ^ 2 * 1)) := by rw [hy]; ring
      _ ≤ _ := by gcongr; linarith [show 0 ≤ (d * t) ^ 6 by positivity]
  · rw [min_eq_right k]
    calc _ ≤ d ^ 4 * ((y ^ 2) ^ 2 * y ^ 2) := by gcongr; exact min_le_right _ _
      _ = (d * t) ^ 6 * (d ^ 2 * (a i ^ 2 * (a i ^ 2 / d ^ 2))) * (a i ^ 2 / d ^ 2) := by
        rw [hy]; field_simp
      _ ≤ (d * t) ^ 6 * (d ^ 2 * (a i ^ 2 * (a i ^ 2 / d ^ 2))) :=
        mul_le_of_le_one_right (by positivity) k
      _ ≤ _ := by gcongr; linarith [show 0 ≤ (d * t) ^ 2 by positivity]

/-- Damping at correlation 1 - 2d², on the range where the small entries see no wrap. -/
theorem prodM_decay {c : ℝ} (hd : d ^ 2 ≤ 1 / 8) (hm : 1 / 2 ≤ endMass a (2 * c))
    (ht : |t| * (2 * c) ≤ 1) :
    ∏ i, modM (d ^ 2) (t * a i) ≤ exp (-((d * t) ^ 2 / 5)) := by
  simp only [modM]
  rw [← exp_sum, exp_le_exp, sum_neg_distrib, ← mul_sum, neg_le_neg_iff]
  have h := end_sine_mass a hm ht
  have k : 0 ≤ d ^ 2 * (1 - d ^ 2) := mul_nonneg (sq_nonneg _) (by linarith)
  have k2 : 7 / 8 * d ^ 2 ≤ d ^ 2 * (1 - d ^ 2) := by nlinarith [sq_nonneg d]
  have := mul_le_mul_of_nonneg_left h k
  have := mul_le_mul_of_nonneg_right k2 (sq_nonneg t)
  nlinarith

end
end Halfspace.Noise.Cross
