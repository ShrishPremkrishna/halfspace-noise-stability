import Noise.Resample

/-! Scalar Taylor bounds with derivative witnesses. Each step only needs the
mean value theorem on a segment parameterized by [0,1]. -/

namespace Halfspace.Noise
open Real Set
noncomputable section

theorem mvt_unit {f g : ℝ → ℝ} {M : ℝ} (hf : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Icc (0:ℝ) 1, |g x| ≤ M) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    |f s - f 0| ≤ M := by
  rcases hs.1.eq_or_lt with h | h
  · rw [← h, sub_self, abs_zero]
    exact (abs_nonneg _).trans (hg 0 (by simp))
  have hsub : Icc (0:ℝ) s ⊆ Icc 0 1 := fun _ hy => ⟨hy.1, hy.2.trans hs.2⟩
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope f g h
    (fun y hy => (hf y (hsub hy)).continuousAt.continuousWithinAt)
    (fun y hy => hf y (hsub (Ioo_subset_Icc_self hy)))
  rw [← (eq_div_iff (sub_pos.mpr h).ne').mp he, abs_mul, sub_zero, abs_of_pos h]
  exact (mul_le_of_le_one_right (abs_nonneg _) hs.2).trans (hg x (hsub (Ioo_subset_Icc_self hx)))

private theorem taylor_step {f g P Q : ℝ → ℝ} {M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (hf : ∀ y, HasDerivAt f (g y) y) (hP : ∀ y, HasDerivAt P (Q y) y)
    (x : ℝ) (h0 : P 0 = f x) (h : ∀ z, |g (x + z) - Q z| ≤ M * |z| ^ k) (d : ℝ) :
    |f (x + d) - P d| ≤ M * |d| ^ (k+1) := by
  let r := fun y => f (x+y) - P y
  have hr (y) : HasDerivAt r (g (x+y) - Q y) y := by
    have h' := (hf (x+y)).comp y ((hasDerivAt_id' y).const_add x)
    rw [mul_one] at h'
    exact h'.sub (hP y)
  have he := mvt_unit (f := fun v => r (v*d)) (g := fun v => (g (x+v*d)-Q (v*d))*d)
    (M := M * |d| ^ (k+1)) (fun v _ => by
      have h' := (hr (v*d)).comp v ((hasDerivAt_id' v).mul_const d)
      rw [one_mul] at h'
      exact h') (fun v hv => by
        rw [abs_mul, pow_succ, ← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        refine (h (v*d)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ?_ _) hM)
        rw [abs_mul, abs_of_nonneg hv.1]
        exact mul_le_of_le_one_left (abs_nonneg _) hv.2) (s := 1) (by simp)
  simpa only [r, zero_mul, one_mul, add_zero, h0, sub_self, sub_zero] using he

variable {f g j k l : ℝ → ℝ} {M : ℝ}

theorem taylor0 (hM : 0 ≤ M) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, |g y| ≤ M) (x d : ℝ) :
    |f (x+d) - f x| ≤ M * |d| ^ 1 := by
  exact taylor_step (P := fun _ => f x) (Q := fun _ => 0) (k := 0) hM hf
    (fun y => hasDerivAt_const y _) x rfl (fun z => by simpa using hg (x+z)) d

theorem taylor1 (hM : 0 ≤ M) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, HasDerivAt g (j y) y) (hj : ∀ y, |j y| ≤ M) (x d : ℝ) :
    |f (x+d) - (f x + d * g x)| ≤ M * |d| ^ 2 := by
  refine taylor_step (P := fun z => f x + z * g x) (Q := fun _ => g x)
    hM hf (fun z => ?_) x (by simp) (taylor0 hM hg hj x) d
  convert ((hasDerivAt_id' z).mul_const (g x)).const_add (f x) using 1
  ring

theorem taylor2 (hM : 0 ≤ M) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, HasDerivAt g (j y) y) (hj : ∀ y, HasDerivAt j (k y) y)
    (hk : ∀ y, |k y| ≤ M) (x d : ℝ) :
    |f (x+d) - (f x + d * g x + d^2/2 * j x)| ≤ M * |d| ^ 3 := by
  refine taylor_step (P := fun z => f x + z * g x + z^2/2 * j x)
    (Q := fun z => g x + z * j x) hM hf (fun z => ?_) x (by simp) (taylor1 hM hg hj hk x) d
  have dz := hasDerivAt_id' z
  convert (((dz.mul_const (g x)).const_add (f x)).add
    (((dz.pow 2).div_const 2).mul_const (j x))) using 1
  ring

theorem taylor3 (hM : 0 ≤ M) (hf : ∀ y, HasDerivAt f (g y) y)
    (hg : ∀ y, HasDerivAt g (j y) y) (hj : ∀ y, HasDerivAt j (k y) y)
    (hk : ∀ y, HasDerivAt k (l y) y) (hl : ∀ y, |l y| ≤ M) (x d : ℝ) :
    |f (x+d) - (f x + d * g x + d^2/2 * j x + d^3/6 * k x)| ≤ M * |d| ^ 4 := by
  refine taylor_step (P := fun z => f x + z * g x + z^2/2 * j x + z^3/6 * k x)
    (Q := fun z => g x + z * j x + z^2/2 * k x) hM hf (fun z => ?_) x (by simp)
      (taylor2 hM hg hj hk hl x) d
  have dz := hasDerivAt_id' z
  convert ((((dz.mul_const (g x)).const_add (f x)).add
    (((dz.pow 2).div_const 2).mul_const (j x))).add
    (((dz.pow 3).div_const 6).mul_const (k x))) using 1
  ring

end
end Halfspace.Noise
