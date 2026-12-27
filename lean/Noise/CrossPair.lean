import Noise.EndMask
import Noise.EndDamping
import Half.CosProd

/-! The second moment of a form against a cosine of another, by pairs of coordinates. -/
namespace Halfspace.Noise.Cross
open Real Finset
noncomputable section
variable {n : ℕ}

def pairM (a : Fin n → ℝ) (t : ℝ) (i j : Fin n) :=
  Ex fun x => sg (x i) * sg (x j) * cos (t * lin a x)

def sqM (a u : Fin n → ℝ) (t : ℝ) := Ex fun x => lin u x ^ 2 * cos (t * lin a x)

theorem sqM_eq (a u : Fin n → ℝ) (t : ℝ) :
    sqM a u t = ∑ i, ∑ j, u i * u j * pairM a t i j := by
  simp only [pairM, ← Ex_mul_left]
  rw [← sum_congr rfl fun i _ => Ex_sum univ fun j x => u i * u j * (sg (x i) * sg (x j) * cos (t * lin a x)),
    ← Ex_sum]
  refine Ex_congr fun x => ?_
  rw [sq, lin, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem pairM_self (a : Fin n → ℝ) (t : ℝ) (i : Fin n) : pairM a t i i = ∏ k, cos (t * a k) := by
  simp only [pairM, sg_mul_self, one_mul, end_ex_cos]

theorem pairM_ne (a : Fin n → ℝ) (t : ℝ) {i j : Fin n} (h : i ≠ j) :
    pairM a t i j = -(sin (t * a i) * sin (t * a j) * ∏ k ∈ (univ.erase i).erase j, cos (t * a k)) := by
  have hs := sum_prod (R := ℂ) (n := n) fun k b =>
    (if k = i then (sg b : ℂ) else 1) * (if k = j then (sg b : ℂ) else 1) *
      Complex.exp ((t * a k * sg b : ℝ) * Complex.I)
  simp only [prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, ← Complex.exp_sum, ← sum_mul] at hs
  rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _
    (mem_erase.mpr ⟨h.symm, mem_univ j⟩)] at hs
  have f1 : ((if i = i then (sg true : ℂ) else 1) * (if i = j then (sg true : ℂ) else 1) *
      Complex.exp ((t * a i * sg true : ℝ) * Complex.I) +
      (if i = i then (sg false : ℂ) else 1) * (if i = j then (sg false : ℂ) else 1) *
      Complex.exp ((t * a i * sg false : ℝ) * Complex.I)) / 2 = Complex.I * (sin (t * a i) : ℝ) := by
    simp only [ite_true, h, ite_false, sg, Bool.false_eq_true, mul_one, mul_neg, Complex.ofReal_one,
      Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    ring
  have f2 : ((if j = i then (sg true : ℂ) else 1) * (if j = j then (sg true : ℂ) else 1) *
      Complex.exp ((t * a j * sg true : ℝ) * Complex.I) +
      (if j = i then (sg false : ℂ) else 1) * (if j = j then (sg false : ℂ) else 1) *
      Complex.exp ((t * a j * sg false : ℝ) * Complex.I)) / 2 = Complex.I * (sin (t * a j) : ℝ) := by
    simp only [ite_true, h.symm, ite_false, sg, Bool.false_eq_true, mul_one, one_mul, mul_neg,
      Complex.ofReal_one, Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
      Complex.ofReal_sin]
    ring
  have f3 : ∏ k ∈ (univ.erase i).erase j, ((if k = i then (sg true : ℂ) else 1) *
      (if k = j then (sg true : ℂ) else 1) * Complex.exp ((t * a k * sg true : ℝ) * Complex.I) +
      (if k = i then (sg false : ℂ) else 1) * (if k = j then (sg false : ℂ) else 1) *
      Complex.exp ((t * a k * sg false : ℝ) * Complex.I)) / 2 =
      ((∏ k ∈ (univ.erase i).erase j, cos (t * a k) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun k hk => ?_
    have h1 := (mem_erase.mp hk).1
    have h2 := (mem_erase.mp (mem_erase.mp hk).2).1
    simp only [h1, h2, ite_false, sg, ite_true, Bool.false_eq_true, mul_one, one_mul, mul_neg,
      Complex.ofReal_neg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  rw [f1, f2, f3] at hs
  have e : (∑ x : Cube n, (sg (x i) : ℂ) * (sg (x j) : ℂ) *
      Complex.exp (∑ k, ((t * a k * sg (x k) : ℝ) : ℂ) * Complex.I)) / 2 ^ n =
      ((-(sin (t * a i) * sin (t * a j) * ∏ k ∈ (univ.erase i).erase j, cos (t * a k)) : ℝ) : ℂ) := by
    refine Eq.trans ?_ (hs.trans ?_)
    · simp only [← sum_mul]
    · push_cast; linear_combination (Complex.sin (t * a i) * Complex.sin (t * a j) *
        ∏ k ∈ (univ.erase i).erase j, Complex.cos (t * a k)) * Complex.I_mul_I
  have e' := congrArg Complex.re e
  rw [show (2 : ℂ) ^ n = ((2 ^ n : ℝ) : ℂ) by push_cast; rfl, Complex.div_ofReal_re, Complex.re_sum,
    Complex.ofReal_re] at e'
  rw [← e', pairM, Ex]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re, lin, mul_sum]
  simp only [mul_assoc]

theorem abs_cos_le_exp (y : ℝ) : |cos y| ≤ exp (-(sin y ^ 2 / 2)) := by
  rw [← abs_of_pos (exp_pos (-(sin y ^ 2 / 2)))]
  apply sq_le_sq.mp
  rw [← exp_natCast_mul]
  have := add_one_le_exp (((2 : ℕ) : ℝ) * -(sin y ^ 2 / 2))
  push_cast at this ⊢
  linarith [sin_sq_add_cos_sq y]

/-- Every mixed mean keeps the full damping up to the factor e. -/
theorem abs_pairM_le (a : Fin n → ℝ) (t : ℝ) (i j : Fin n) :
    |pairM a t i j| ≤ ((if i = j then 1 else 0) + |sin (t * a i)| * |sin (t * a j)|) *
      (exp 1 * exp (-((∑ k, sin (t * a k) ^ 2) / 2))) := by
  have full : ∏ k, exp (-(sin (t * a k) ^ 2 / 2)) = exp (-((∑ k, sin (t * a k) ^ 2) / 2)) := by
    rw [← exp_sum, sum_neg_distrib, sum_div]
  set E := exp (-((∑ k, sin (t * a k) ^ 2) / 2))
  have hE : 0 < E := exp_pos _
  have one : 1 ≤ exp 1 := one_le_exp zero_le_one
  by_cases h : i = j
  · subst h
    rw [pairM_self, abs_prod, ite_eq_left rfl]
    have : ∏ k, |cos (t * a k)| ≤ E :=
      (prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => abs_cos_le_exp _).trans_eq full
    have h2 : 0 ≤ |sin (t * a i)| * |sin (t * a i)| := by positivity
    have h3 : E ≤ exp 1 * E := le_mul_of_one_le_left hE.le one
    nlinarith [mul_nonneg h2 (mul_nonneg (exp_pos 1).le hE.le)]
  · rw [pairM_ne a t h, abs_neg, abs_mul, abs_mul, ite_eq_right h, zero_add]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_prod]
    refine (prod_le_prod₀ (fun k _ => abs_nonneg _) fun k _ => abs_cos_le_exp _).trans ?_
    rw [← mul_prod_erase univ _ (mem_univ i), ← mul_prod_erase (univ.erase i) _
      (mem_erase.mpr ⟨Ne.symm h, mem_univ j⟩)] at full
    rw [← full]
    set R := ∏ k ∈ (univ.erase i).erase j, exp (-(sin (t * a k) ^ 2 / 2))
    have hR : 0 ≤ R := prod_nonneg fun k _ => (exp_pos _).le
    have : 1 ≤ exp 1 * (exp (-(sin (t * a i) ^ 2 / 2)) * exp (-(sin (t * a j) ^ 2 / 2))) := by
      rw [← exp_add, ← exp_add]
      exact one_le_exp (by linarith [sin_sq_le_one (t * a i), sin_sq_le_one (t * a j)])
    calc R = 1 * R := (one_mul R).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right this hR
      _ = _ := by ring

theorem sqM_bound (a u : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (t : ℝ) :
    |sqM a u t| ≤ exp 1 * dot u u * (1 + t ^ 2) * exp (-((∑ k, sin (t * a k) ^ 2) / 2)) := by
  rw [sqM_eq]
  set E := exp (-((∑ k, sin (t * a k) ^ 2) / 2))
  have hE : 0 < E := exp_pos _
  have cs : (∑ i, |u i| * |sin (t * a i)|) ^ 2 ≤ dot u u * t ^ 2 := by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    simp only [sq_abs]
    rw [← dot_self_eq]
    refine mul_le_mul_of_nonneg_left ?_ (dot_self_nonneg u)
    calc _ ≤ ∑ i, t ^ 2 * a i ^ 2 := sum_le_sum fun i _ => by
          rw [← mul_pow]; exact sin_sq_le_sq
      _ = _ := by rw [← mul_sum, ha, mul_one]
  calc _ ≤ ∑ i, ∑ j, |u i| * |u j| * (((if i = j then 1 else 0) +
        |sin (t * a i)| * |sin (t * a j)|) * (exp 1 * E)) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_pairM_le a t i j) (by positivity)
    _ = (dot u u + (∑ i, |u i| * |sin (t * a i)|) ^ 2) * (exp 1 * E) := by
        have e1 : dot u u = ∑ i, ∑ j, |u i| * |u j| * (if i = j then 1 else 0) := by
          simp [dot, abs_mul_abs_self]
        rw [e1, sq, sum_mul_sum, ← sum_add_distrib, sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [← sum_add_distrib, sum_mul]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ (dot u u + dot u u * t ^ 2) * (exp 1 * E) := by gcongr
    _ = _ := by ring

end
end Halfspace.Noise.Cross
