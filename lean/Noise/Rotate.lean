import Noise.Defs
import Half.XaThreshold

/-! Test the Chow vector on a perturbation perpendicular to the original normal.
All estimates here allow zeros of the linear form, with sign zero there. -/

namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def mass4 (a : Fin n → ℝ) : ℝ := ∑ i, a i ^ 4

def chow (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  Ex fun x => Real.sign (lin a x) * sg (x i)

def direction (a : Fin n → ℝ) := hat (chow a)

theorem chow_sq (a : Fin n → ℝ) : dot (chow a) (chow a) = W a :=
  dot_self_eq _

theorem chow_support (a z : Fin n → ℝ) : dot z (chow a) ≤ Ex (fun x => |lin z x|) := by
  unfold chow
  rw [← Ex_mul_lin]
  apply Ex_mono
  intro x
  rcases lt_trichotomy (lin a x) 0 with h | h | h
  · rw [Real.sign_of_neg h, neg_one_mul]
    exact neg_le_abs _
  · simp [h]
  · rw [Real.sign_of_pos h, one_mul]
    exact le_abs_self _

theorem chow_at_normal (a : Fin n → ℝ) : dot a (chow a) = Ex (fun x => |lin a x|) := by
  unfold chow
  rw [← Ex_mul_lin]
  simp only [sign_mul_abs']

theorem chow_mean (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) :
    |dot a (chow a) - k0| ≤ 8 * mass4 a := by
  rw [chow_at_normal]
  simpa only [add_zero, Q_zero, mass4] using X.mean_error a ha 0

theorem mass4_nonneg (a : Fin n → ℝ) : 0 ≤ mass4 a :=
  sum_nonneg fun i _ => by positivity

theorem mass4_pos (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) : 0 < mass4 a := by
  obtain ⟨i, _, hi⟩ := exists_ne_zero_of_sum_ne_zero (ha.trans_ne one_ne_zero)
  refine lt_of_lt_of_le ?_ (single_le_sum (f := fun i => a i ^ 4)
    (fun j _ => by positivity) (mem_univ i))
  have h : a i ≠ 0 := by intro h; simp [h] at hi
  positivity

theorem mass4_le_dot_sq (a : Fin n → ℝ) : mass4 a ≤ dot a a ^ 2 := by
  calc
    _ ≤ ∑ i, a i ^ 2 * dot a a := by
      refine sum_le_sum fun i _ => ?_
      rw [show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring]
      exact mul_le_mul_of_nonneg_left (sq_le_dot a i) (sq_nonneg _)
    _ = _ := by rw [← sum_mul, ← dot_self_eq, sq]

theorem mass4_add_le (a b : Fin n → ℝ) :
    mass4 (a+b) ≤ 8 * (mass4 a + mass4 b) := by
  simp only [mass4, ← sum_add_distrib, mul_sum, Pi.add_apply]
  refine sum_le_sum fun i _ => ?_
  have h : (a i + b i) ^ 2 ≤ 2 * (a i ^ 2 + b i ^ 2) := by nlinarith [sq_nonneg (a i - b i)]
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) h 2, sq_nonneg (a i ^ 2 - b i ^ 2)]

theorem mass4_smul (r : ℝ) (a : Fin n → ℝ) : mass4 (r • a) = r ^ 4 * mass4 a := by
  simp only [mass4, Pi.smul_apply, smul_eq_mul, mul_pow, mul_sum]

theorem fourth_perturb (a v : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (hv : dot v v = 1) :
    mass4 (a + √(mass4 a) • v) ≤ 16 * mass4 a := by
  have h : mass4 a ≤ 1 := by simpa only [dot_self_eq, ha, one_pow] using mass4_le_dot_sq a
  have h' : mass4 v ≤ 1 := by simpa only [hv, one_pow] using mass4_le_dot_sq v
  have h0 := mass4_nonneg a
  refine (mass4_add_le _ _).trans ?_
  rw [mass4_smul, show 4 = 2 * 2 from rfl, pow_mul, sq_sqrt h0]
  nlinarith [mul_le_of_le_one_right (sq_nonneg (mass4 a)) h']

theorem k0_bounds : 1/2 ≤ k0 ∧ k0 ≤ 1 := by
  have h : 1/4 ≤ k0 ^ 2 := by
    rw [k0_sq, le_div_iff₀ pi_pos]
    linarith [pi_lt_four]
  have h' : k0 ^ 2 ≤ 1 := by
    rw [k0_sq, div_le_iff₀ pi_pos]
    linarith [pi_gt_three]
  constructor <;> nlinarith [k0_pos]

theorem mean_upper (z : Fin n → ℝ) (hz : 1 ≤ dot z z) :
    Ex (fun x => |lin z x|) ≤ √(dot z z) * (k0 + 8 * mass4 z) := by
  have h : z ≠ 0 := fun he => by rw [(dot_self_eq_zero z).2 he] at hz; linarith
  have hu := hat_self h
  rw [dot_self_eq] at hu
  have hm := (abs_le.mp (chow_mean _ hu)).2
  rw [chow_at_normal] at hm
  have hs := hat_pos h
  have hh : mass4 (hat z) ≤ mass4 z := by
    rw [hat, mass4_smul]
    exact mul_le_of_le_one_left (mass4_nonneg z)
      (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_sqrt.mpr hz)))
  have e : ∀ x, |lin z x| = √(dot z z) * |lin (hat z) x| := fun x => by
    rw [lin_hat z x, abs_mul, abs_of_pos hs]
  rw [Ex_congr e, Ex_mul_left]
  exact mul_le_mul_of_nonneg_left (by linarith) hs.le

theorem perturb_upper (a v : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1)
    (hv : dot v v = 1) (ho : dot a v = 0) :
    dot (a + √(mass4 a) • v) (chow a) ≤ k0 + 257 * mass4 a := by
  have h0 := mass4_nonneg a
  have h1 : mass4 a ≤ 1 := by simpa only [dot_self_eq, ha, one_pow] using mass4_le_dot_sq a
  have h : dot (a + √(mass4 a) • v) (a + √(mass4 a) • v) = 1 + mass4 a := by
    rw [dot_add_self, dot_smul_left, dot_smul_right, dot_smul_right,
      ho, hv, dot_self_eq, ha, mul_one, mul_self_sqrt h0]
    ring
  refine (chow_support _ _).trans ((mean_upper _ (by rw [h]; linarith)).trans ?_)
  rw [h]
  have hs := sqrt_nonneg (1 + mass4 a)
  have hs1 : √(1 + mass4 a) ≤ 1 + mass4 a := by
    nlinarith [sq_sqrt (show 0 ≤ 1 + mass4 a by linarith)]
  have hk := mul_le_mul_of_nonneg_right hs1 k0_pos.le
  have hb := mul_le_mul (show √(1 + mass4 a) ≤ 2 by linarith)
    (fourth_perturb a v ha hv) (mass4_nonneg _) (by norm_num)
  linarith [mul_le_of_le_one_right h0 k0_bounds.2]

end
end Halfspace.Noise
