import Noise.EndDamping
import Noise.Kernel

/-! Polar form of one flipped sign, for any correlation, and its two scalar errors. -/
namespace Halfspace.Noise.Cross
open Real Finset
noncomputable section
variable {n : ℕ}

/-- Modulus and phase of cos y + i ρ sin y, with ρ = 1 - 2e. -/
def modF (e y : ℝ) := √(1 - 4 * e * (1 - e) * sin y ^ 2)
def angA (e y : ℝ) := 1 - e * (1 - cos (2 * y))
def angB (e y : ℝ) := e * sin (2 * y)
def angF (e y : ℝ) := y - arctan (angB e y / angA e y)

theorem angA_pos {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (y : ℝ) : 3 / 4 ≤ angA e y := by
  unfold angA; nlinarith [neg_one_le_cos (2 * y), cos_le_one (2 * y)]

theorem ang_sq (e y : ℝ) : angA e y ^ 2 + angB e y ^ 2 = 1 - 4 * e * (1 - e) * sin y ^ 2 := by
  unfold angA angB
  rw [cos_two_mul, sin_two_mul]
  linear_combination (4 * e - 4 * e ^ 2 + 4 * e ^ 2 * cos y ^ 2) * sin_sq_add_cos_sq y

theorem mod_ang {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (y : ℝ) :
    modF e y * cos (angF e y) = cos y ∧ modF e y * sin (angF e y) = (1 - 2 * e) * sin y := by
  have hA := angA_pos h0 h1 y
  have hA0 : 0 < angA e y := by linarith
  have hm : modF e y = angA e y * √(1 + (angB e y / angA e y) ^ 2) := by
    rw [modF, ← ang_sq, ← sqrt_sq hA0.le, ← sqrt_mul (sq_nonneg _), sqrt_sq hA0.le]
    congr 1; field_simp
  have hs : 0 < √(1 + (angB e y / angA e y) ^ 2) := by positivity
  have c1 : modF e y * cos (arctan (angB e y / angA e y)) = angA e y := by
    rw [hm, cos_arctan]; field_simp
  have c2 : modF e y * sin (arctan (angB e y / angA e y)) = angB e y := by
    rw [hm, sin_arctan]; field_simp
  rw [angF, cos_sub, sin_sub]
  have eA : angA e y = 1 - 2 * e * sin y ^ 2 := by
    rw [angA, cos_two_mul]; linear_combination (2 * e) * sin_sq_add_cos_sq y
  have eB : angB e y = 2 * e * sin y * cos y := by rw [angB, sin_two_mul]; ring
  constructor
  · linear_combination cos y * c1 + sin y * c2 + cos y * eA + sin y * eB
  · linear_combination sin y * c1 - cos y * c2 + sin y * eA - cos y * eB -
      (2 * e * sin y) * sin_sq_add_cos_sq y

theorem ang_deriv {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (y : ℝ) :
    HasDerivAt (fun y => angF e y - (1 - 2 * e) * y)
      (4 * e * (1 - e) * (1 - 2 * e) * sin y ^ 2 / (1 - 4 * e * (1 - e) * sin y ^ 2)) y := by
  have hA0 : 0 < angA e y := by linarith [angA_pos h0 h1 y]
  have d2 : HasDerivAt (fun y : ℝ => 2 * y) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
  have dA : HasDerivAt (angA e) (-(e * (sin (2 * y) * 2))) y := by
    have := ((d2.cos.const_sub 1).const_mul e).const_sub 1
    refine this.congr_deriv ?_; ring
  have dB : HasDerivAt (angB e) (e * (cos (2 * y) * 2)) y := d2.sin.const_mul e
  have h := ((hasDerivAt_id y).sub (dB.div dA hA0.ne').arctan).sub
    ((hasDerivAt_id y).const_mul (1 - 2 * e))
  refine h.congr_deriv ?_
  have hq : 0 < angA e y ^ 2 + angB e y ^ 2 := by positivity
  have e1 : 1 / (1 + (angB e y / angA e y) ^ 2) *
      ((e * (cos (2 * y) * 2) * angA e y - angB e y * -(e * (sin (2 * y) * 2))) / angA e y ^ 2) =
      (e * (cos (2 * y) * 2) * angA e y - angB e y * -(e * (sin (2 * y) * 2))) /
        (angA e y ^ 2 + angB e y ^ 2) := by
    field_simp
  have hq' := hq
  rw [ang_sq] at e1 hq'
  rw [Pi.div_apply, e1, eq_div_iff hq'.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hq'.ne',
    angA, angB, cos_two_mul, sin_two_mul]
  linear_combination (-4 * e + 4 * e ^ 2 - 8 * e ^ 2 * cos y ^ 2) * sin_sq_add_cos_sq y

/-- The phase error of one factor. -/
theorem ang_error {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (y : ℝ) :
    |angF e y - (1 - 2 * e) * y| ≤ 8 * e * min 1 (y ^ 2) * |y| := by
  have h := (convex_Icc (-|y|) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun y => angF e y - (1 - 2 * e) * y) (C := 8 * e * min 1 (y ^ 2))
    (fun u _ => (ang_deriv h0 h1 u).hasDerivWithinAt) (fun u hu => ?_)
    (show (0 : ℝ) ∈ _ by simp) (show y ∈ _ from ⟨neg_abs_le y, le_abs_self y⟩)
  · simpa [angF, angB] using h
  · have hs1 := sin_sq_le_one u
    have hs2 : sin u ^ 2 ≤ min 1 (y ^ 2) :=
      le_min hs1 ((sin_sq_le_sq (x := u)).trans (sq_le_sq.mpr (by simpa using abs_le.mpr hu)))
    have hs0 := sq_nonneg (sin u)
    have hp : 0 ≤ e * (1 - e) := mul_nonneg h0 (by linarith)
    have hq : 1 / 2 ≤ 1 - 4 * e * (1 - e) * sin u ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hs1 hp, sq_nonneg e]
    have hn : 0 ≤ 4 * e * (1 - e) * (1 - 2 * e) * sin u ^ 2 := by
      have : 0 ≤ 1 - 2 * e := by linarith
      have : 0 ≤ 1 - e := by linarith
      positivity
    rw [norm_of_nonneg (div_nonneg hn (by linarith)), div_le_iff₀ (by linarith)]
    have k1 : 4 * e * (1 - e) * (1 - 2 * e) * sin u ^ 2 ≤ 4 * e * sin u ^ 2 := by
      have : (1 - e) * (1 - 2 * e) ≤ 1 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg h0 hs0)]
    have k2 : 0 ≤ e * min 1 (y ^ 2) := mul_nonneg h0 (hs0.trans hs2)
    nlinarith [mul_le_mul_of_nonneg_left hs2 h0, mul_le_mul_of_nonneg_left hq k2]

private theorem sq_sub_sin (y : ℝ) : y ^ 2 - sin y ^ 2 ≤ min (y ^ 2) (y ^ 4) := by
  refine le_min (by linarith [sq_nonneg (sin y)]) ?_
  have h1 := abs_le.mp (abs_sin_sub_le y)
  have h2 := abs_le.mp (abs_sin_le_abs (x := y))
  have e : y ^ 4 = |y| ^ 4 := (Even.pow_abs (by decide) y).symm
  rcases abs_cases y with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at h1 h2 e <;> rw [e]
  · have : y ^ 2 - sin y ^ 2 = (y - sin y) * (y + sin y) := by ring
    rw [this]
    have := mul_le_mul (show y - sin y ≤ y ^ 3 / 6 by linarith) (show y + sin y ≤ 2 * y by linarith)
      (by linarith) (by positivity)
    nlinarith [pow_nonneg h' 4]
  · have : y ^ 2 - sin y ^ 2 = (sin y - y) * (-y - sin y) := by ring
    rw [this]
    have hh : 0 ≤ (-y) ^ 3 := pow_nonneg (by linarith) 3
    have := mul_le_mul (show sin y - y ≤ (-y) ^ 3 / 6 by linarith)
      (show -y - sin y ≤ 2 * -y by linarith) (by linarith) (by positivity)
    nlinarith [pow_nonneg (show 0 ≤ -y by linarith) 4]

/-- The majorant of both moduli. -/
def modM (e y : ℝ) := exp (-(2 * e * (1 - e) * sin y ^ 2))
def modG (e y : ℝ) := exp (-(2 * e * (1 - e) * y ^ 2))

theorem mod_error {e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1 / 8) (y : ℝ) :
    modF e y ≤ modM e y ∧ modG e y ≤ modM e y ∧
    |modF e y - modG e y| ≤ 4 * e * min (y ^ 2) (y ^ 4) * modM e y := by
  have hs0 := sq_nonneg (sin y)
  have hs1 := sin_sq_le_one y
  have hp : 0 ≤ e * (1 - e) := mul_nonneg h0 (by linarith)
  set v := 2 * e * (1 - e) * sin y ^ 2 with hv
  have v0 : 0 ≤ v := by rw [hv]; nlinarith [mul_nonneg hp hs0]
  have v1 : v ≤ 1 / 4 := by rw [hv]; nlinarith [mul_le_mul_of_nonneg_left hs1 hp, sq_nonneg e]
  have eF : modF e y = √(1 - 2 * v) := by rw [modF, hv]; congr 1; ring
  have eM : modM e y = exp (-v) := rfl
  have m1 := add_one_le_exp (-v)
  have a1 : modF e y ≤ modM e y := by
    rw [eF, eM, sqrt_le_left (exp_pos _).le, ← exp_natCast_mul]
    have := add_one_le_exp ((2 : ℕ) * -v : ℝ)
    push_cast at this ⊢; linarith
  have a2 : modG e y ≤ modM e y := by
    rw [modG, modM]
    exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (sin_sq_le_sq (x := y)) hp])
  refine ⟨a1, a2, ?_⟩
  have M0 : 3 / 4 ≤ modM e y := by rw [eM]; linarith
  set E := min (y ^ 2) (y ^ 4) with hE
  have E0 : 0 ≤ E := le_min (by positivity) (by positivity)
  have s4 : sin y ^ 4 ≤ E := by
    refine le_min ?_ ?_
    · have := sin_sq_le_sq (x := y); nlinarith
    · have := pow_le_pow_left₀ hs0 (sin_sq_le_sq (x := y)) 2; nlinarith
  have b1 : modM e y - modF e y ≤ 3 * v ^ 2 := by
    have l : 1 - v - 2 * v ^ 2 ≤ modF e y := by
      rw [eF]; apply le_sqrt_of_sq_le; nlinarith [mul_nonneg v0 (sq_nonneg v), sq_nonneg (v ^ 2)]
    have u : modM e y ≤ 1 - v + v ^ 2 := by
      rw [eM]
      have := abs_le.mp (abs_exp_sub_one_sub_id_le (x := -v) (by rw [abs_neg, abs_of_nonneg v0]; linarith))
      nlinarith
    linarith
  have b2 : modM e y - modG e y ≤ modM e y * (2 * e * (1 - e) * E) := by
    have : modG e y = modM e y * exp (-(2 * e * (1 - e) * (y ^ 2 - sin y ^ 2))) := by
      rw [modG, modM, ← exp_add]; congr 1; ring
    have k := add_one_le_exp (-(2 * e * (1 - e) * (y ^ 2 - sin y ^ 2)))
    have k' := mul_le_mul_of_nonneg_left (sq_sub_sin y) hp
    rw [this]
    nlinarith
  have b3 : 3 * v ^ 2 ≤ modM e y * (2 * e * E) := by
    have : v ^ 2 ≤ e * E / 2 := by
      have e1 : v ^ 2 = (4 * e * (1 - e) ^ 2) * (e * sin y ^ 4) := by rw [hv]; ring
      have e2 : 4 * e * (1 - e) ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg e, mul_nonneg h0 (sq_nonneg e)]
      rw [e1]
      calc _ ≤ 1 / 2 * (e * E) := by gcongr
        _ = _ := by ring
    nlinarith [mul_nonneg h0 E0]
  have hh : 2 * e * (1 - e) * E ≤ 2 * e * E := by nlinarith [mul_nonneg (mul_nonneg h0 h0) E0]
  have hh' := mul_le_mul_of_nonneg_left hh (show 0 ≤ modM e y by linarith)
  have hz : 0 ≤ modM e y * (2 * e * E) := by positivity
  rw [abs_le]
  constructor <;> nlinarith

/-- Telescoping with a multiplicative majorant. -/
theorem prod_rel {ι : Type*} (s : Finset ι) (x y m E : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i)
    (hxm : ∀ i, x i ≤ m i) (hym : ∀ i, y i ≤ m i) (h : ∀ i, |x i - y i| ≤ E i * m i) :
    |∏ i ∈ s, x i - ∏ i ∈ s, y i| ≤ (∑ i ∈ s, E i) * ∏ i ∈ s, m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, prod_insert ha]
    have m0 : 0 ≤ m a := (hx a).trans (hxm a)
    have hyp : ∏ i ∈ s, y i ≤ ∏ i ∈ s, m i := prod_le_prod₀ (fun i _ => hy i) fun i _ => hym i
    calc |x a * ∏ i ∈ s, x i - y a * ∏ i ∈ s, y i|
        = |x a * (∏ i ∈ s, x i - ∏ i ∈ s, y i) + (x a - y a) * ∏ i ∈ s, y i| := by ring_nf
      _ ≤ x a * |∏ i ∈ s, x i - ∏ i ∈ s, y i| + |x a - y a| * ∏ i ∈ s, y i := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (hx a), abs_of_nonneg (prod_nonneg fun i _ => hy i)]
      _ ≤ m a * ((∑ i ∈ s, E i) * ∏ i ∈ s, m i) + (E a * m a) * ∏ i ∈ s, m i :=
        add_le_add (mul_le_mul (hxm a) ih (abs_nonneg _) m0)
          (mul_le_mul (h a) hyp (prod_nonneg fun i _ => hy i) ((abs_nonneg _).trans (h a)))
      _ = _ := by ring

end
end Halfspace.Noise.Cross
