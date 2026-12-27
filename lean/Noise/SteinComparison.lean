import Noise.SteinSolution

namespace Halfspace.Noise
open Real MeasureTheory Filter Topology Set
noncomputable section

lemma local_mvt {f g : ℝ → ℝ} {x y C : ℝ} (hd : ∀ z, HasDerivAt f (g z) z)
    (hb : ∀ z, |z - x| ≤ |y - x| → |g z| ≤ C) : |f y - f x| ≤ C * |y - x| := by
  have h := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z _ => (hd z).hasDerivWithinAt) (C := C)
    (fun z hz => by rw [norm_eq_abs]; exact hb z (abs_sub_left_of_mem_uIcc hz))
    left_mem_uIcc right_mem_uIcc
  simpa only [norm_eq_abs] using h

lemma taylor_one {F : ℝ → ℝ} {C : ℝ} (hd : Differentiable ℝ F)
    (hC : 0 ≤ C) (hb : Lip (deriv F) C) (x y : ℝ) :
    |F y - F x - (y - x) * deriv F x| ≤ C * |y - x| ^ 2 := by
  have he (z : ℝ) : HasDerivAt (fun w => F w - w * deriv F x) (deriv F z - deriv F x) z := by
    simpa using! (hd z).hasDerivAt.sub ((hasDerivAt_id z).mul_const (deriv F x))
  have h := local_mvt (x := x) (y := y) he (C := C * |y - x|) fun z hz =>
    (hb z x).trans (mul_le_mul_of_nonneg_left hz hC)
  rw [show F y - F x - (y - x) * deriv F x =
    F y - y * deriv F x - (F x - x * deriv F x) by ring, sq, ← mul_assoc]
  exact h

variable {n : ℕ}

lemma flip_mean (i : Fin n) (F : Cube n → ℝ) :
    Ex (fun x => sg (x i) * (F x - F (fl i x)) / 2) = Ex (fun x => F x * sg (x i)) := by
  have h := Ex_equiv (fl i) (fun x => F x * sg (x i))
  simp only [sg_fl, ite_true, mul_neg, Ex_neg] at h
  have he (x : Cube n) : sg (x i) * (F x - F (fl i x)) / 2 =
      (F x * sg (x i) - F (fl i x) * sg (x i)) / 2 := by ring
  rw [Ex_congr he, Ex_div, Ex_sub]
  linarith

lemma Ex_abs_bound {F : Cube n → ℝ} {C : ℝ} (h : ∀ x, |F x| ≤ C) : |Ex F| ≤ C :=
  (abs_Ex_le _).trans ((Ex_mono h).trans_eq (Ex_const _))

lemma centered_difference (u : Fin n → ℝ) (i : Fin n) {F : ℝ → ℝ} {C : ℝ}
    (hd : Differentiable ℝ F) (hC : 0 ≤ C) (hb : Lip (deriv F) C) :
    |Ex (fun x => F (lin u x) * sg (x i)) - u i * Ex (fun x => deriv F (lin u x))| ≤
      2 * C * |u i| ^ 2 := by
  rw [← flip_mean i (fun x => F (lin u x)), ← Ex_mul_left, ← Ex_sub]
  refine Ex_abs_bound fun x => ?_
  have ht := taylor_one hd hC hb (lin u x) (lin u (fl i x))
  rw [lin_fl, sub_right_comm (lin u x) (2 * _) (lin u x), sub_self, zero_sub,
    abs_neg, abs_mul, abs_mul, abs_sg, mul_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht
  rw [lin_fl]
  rw [mul_pow, sq_abs] at ht
  cases e : x i <;> rw [e] at ht <;> norm_num [sg] at ht ⊢ <;>
    rw [abs_le] <;> rw [abs_le] at ht <;> constructor <;> linarith

/-- Sum the coordinate estimates, with a common cubic correction (zero for nonsmooth tests). -/
lemma sum_stein_edges {u : Fin n → ℝ} (hu : (∑ i, u i ^ 2) = 1)
    {q : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hq : Lip q L)
    (c : ℝ) (e : Fin n → ℝ)
    (he : ∀ i, |Ex (fun x => stein q (lin u x) * sg (x i)) -
      u i * Ex (fun x => deriv (stein q) (lin u x)) + u i ^ 3 / 3 * c| ≤ e i) :
    |Ex (fun x => q (lin u x)) - Eg q - (∑ i, u i ^ 4) / 3 * c| ≤ ∑ i, |u i| * e i := by
  let F := fun x => stein q (lin u x)
  let d := Ex (fun x => deriv (stein q) (lin u x))
  let a := fun i => Ex (fun x => F x * sg (x i))
  have hd : d = (∑ i, u i * a i) + (Ex (fun x => q (lin u x)) - Eg q) := by
    have hh (x : Cube n) : deriv (stein q) (lin u x) =
        F x * lin u x + (q (lin u x) - Eg q) := by
      rw [(hq.stein_deriv hL _).deriv, mul_comm]
    unfold d
    rw [Ex_congr hh, Ex_add, Ex_sub, Ex_const, Ex_mul_lin]
    rfl
  have hs : (∑ i, u i * (a i - u i * d + u i ^ 3 / 3 * c)) =
      -(Ex (fun x => q (lin u x)) - Eg q - (∑ i, u i ^ 4) / 3 * c) := by
    calc
      _ = ∑ i, (u i * a i - u i ^ 2 * d + u i ^ 4 * (c / 3)) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hu]
        linarith
  rw [← abs_neg, ← hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)

theorem stein_comparison : SteinComparison := by
  intro n u hu q L hL hq
  have h := sum_stein_edges hu hL hq 0 (fun i => 2 * (11 * L) * |u i| ^ 2) (fun i => by
    rw [mul_zero, add_zero]
    exact centered_difference u i (fun x => (hq.stein_deriv hL x).differentiableAt)
      (by positivity) (hq.stein_lip hL))
  rw [mul_zero, sub_zero] at h
  rw [Finset.mul_sum]
  refine h.trans (Finset.sum_le_sum fun i _ => ?_)
  linarith [mul_nonneg hL (pow_nonneg (abs_nonneg (u i)) 3)]

end
end Halfspace.Noise
