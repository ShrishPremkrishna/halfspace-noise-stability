import Noise.CrossPair

/-! At a fixed frequency the form is asymptotically independent of an orthogonal one. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology
noncomputable section
variable {n : ℕ}

theorem tan_close {y : ℝ} (h : |y| ≤ 1) : |tan y - y| ≤ 2 * |y| ^ 3 := by
  have hc : 1 / 2 ≤ cos y := by
    have := one_sub_sq_div_two_le_cos (x := y)
    nlinarith [sq_abs y, abs_nonneg y]
  have h0 : 0 < cos y := by linarith
  have e : tan y - y = ((sin y - y) + y * (1 - cos y)) / cos y := by
    rw [tan_eq_sin_div_cos]; field_simp; ring
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have h1 := abs_sin_sub_le y
  have h2 := one_sub_cos_le y
  have h3 : 0 ≤ |y| ^ 3 := by positivity
  calc _ ≤ |sin y - y| + |y| * |1 - cos y| := (abs_add_le _ _).trans_eq (by rw [abs_mul])
    _ ≤ |y| ^ 3 / 6 + |y| * (y ^ 2 / 2) := by gcongr
    _ = 2 / 3 * |y| ^ 3 := by rw [← sq_abs]; ring
    _ ≤ _ := by nlinarith

theorem sqM_small (a u : Fin n → ℝ) (t : ℝ) (h : ∀ i, |t * a i| ≤ 1) :
    sqM a u t = (∏ k, cos (t * a k)) * (dot u u - (∑ i, u i * tan (t * a i)) ^ 2 +
      ∑ i, u i ^ 2 * tan (t * a i) ^ 2) := by
  have hc (i) : cos (t * a i) ≠ 0 := by
    refine (cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · linarith [(abs_le.mp (h i)).1, pi_gt_three]
    · linarith [(abs_le.mp (h i)).2, pi_gt_three]
  set P := ∏ k, cos (t * a k) with hP
  have e (i j : Fin n) : pairM a t i j = P * ((if i = j then 1 + tan (t * a i) ^ 2 else 0) -
      tan (t * a i) * tan (t * a j)) := by
    by_cases hij : i = j
    · subst hij; rw [pairM_self, ite_eq_left rfl]; ring
    · rw [pairM_ne a t hij, ite_eq_right hij, hP, ← mul_prod_erase univ _ (mem_univ i),
        ← mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩),
        tan_eq_sin_div_cos, tan_eq_sin_div_cos]
      have := hc i
      have := hc j
      field_simp; ring
  have f1 : dot u u + ∑ i, u i ^ 2 * tan (t * a i) ^ 2 =
      ∑ i, ∑ j, u i * u j * (if i = j then 1 + tan (t * a i) ^ 2 else 0) := by
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [dot, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sqM_eq, show dot u u - (∑ i, u i * tan (t * a i)) ^ 2 + ∑ i, u i ^ 2 * tan (t * a i) ^ 2 =
    (dot u u + ∑ i, u i ^ 2 * tan (t * a i) ^ 2) - (∑ i, u i * tan (t * a i)) ^ 2 by ring, f1, sq,
    sum_mul_sum, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib, mul_sum]
  exact sum_congr rfl fun j _ => by rw [e]; ring

theorem sqM_close (a u : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) {t h M : ℝ} (hM : dot u u ≤ M)
    (hh : ∀ i, |a i| ≤ h) (hth : |t| * h ≤ 1) :
    |sqM a u t - exp (-t ^ 2 / 2) * dot u u| ≤
      |∏ k, cos (t * a k) - exp (-t ^ 2 / 2)| * M +
        ((|t| * |dot u a| + √M * (2 * |t| * (|t| * h) ^ 2)) ^ 2 + 9 * (|t| * h) ^ 2 * M) := by
  have hy (i) : |t * a i| ≤ |t| * h := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hh i) (abs_nonneg t)
  have hy1 (i) := (hy i).trans hth
  have hu := dot_self_nonneg u
  have hM0 : 0 ≤ M := hu.trans hM
  rw [sqM_small a u t hy1]
  set P := ∏ k, cos (t * a k)
  have hP : |P| ≤ 1 := by
    rw [abs_prod]; exact prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => abs_cos_le_one _
  have b1 : |∑ i, u i * tan (t * a i)| ≤ |t| * |dot u a| + √M * (2 * |t| * (|t| * h) ^ 2) := by
    have e : ∑ i, u i * tan (t * a i) = t * dot u a + ∑ i, u i * (tan (t * a i) - t * a i) := by
      rw [dot, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add (abs_mul _ _).le ?_)
    have cs := sum_mul_sq_le_sq_mul_sq univ u (fun i => tan (t * a i) - t * a i)
    have s2 : ∑ i, (tan (t * a i) - t * a i) ^ 2 ≤ (2 * |t| * (|t| * h) ^ 2) ^ 2 := by
      calc _ ≤ ∑ i, (2 * |t| * (|t| * h) ^ 2) ^ 2 * a i ^ 2 := sum_le_sum fun i _ => by
            rw [← sq_abs, ← sq_abs (a i), ← mul_pow]
            refine pow_le_pow_left₀ (abs_nonneg _) ((tan_close (hy1 i)).trans ?_) 2
            calc _ = 2 * |t * a i| ^ 2 * (|t| * |a i|) := by rw [← abs_mul]; ring
              _ ≤ 2 * (|t| * h) ^ 2 * (|t| * |a i|) := by gcongr; exact hy i
              _ = _ := by ring
        _ = _ := by rw [← mul_sum, ha, mul_one]
    rw [← sqrt_sq_eq_abs]
    refine sqrt_le_iff.mpr ⟨by positivity, cs.trans ?_⟩
    rw [mul_pow, sq_sqrt hM0, ← dot_self_eq]
    exact mul_le_mul hM s2 (sum_nonneg fun _ _ => sq_nonneg _) hM0
  have b2 : ∑ i, u i ^ 2 * tan (t * a i) ^ 2 ≤ 9 * (|t| * h) ^ 2 * M := by
    calc _ ≤ ∑ i, u i ^ 2 * (9 * (|t| * h) ^ 2) := sum_le_sum fun i _ => by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          have k1 := tan_close (hy1 i)
          have k2 : |tan (t * a i)| ≤ 3 * |t * a i| := by
            have : |t * a i| ^ 3 ≤ |t * a i| := pow_le_of_le_one (abs_nonneg _) (hy1 i) (by norm_num)
            linarith [abs_sub_abs_le_abs_sub (tan (t * a i)) (t * a i)]
          rw [← sq_abs]
          calc _ ≤ (3 * (|t| * h)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) (k2.trans (by linarith [hy i])) 2
            _ = _ := by ring
      _ = 9 * (|t| * h) ^ 2 * dot u u := by rw [← sum_mul, dot_self_eq]; ring
      _ ≤ _ := by gcongr
  have b2' : 0 ≤ ∑ i, u i ^ 2 * tan (t * a i) ^ 2 := sum_nonneg fun _ _ => by positivity
  set V := ∑ i, u i * tan (t * a i)
  set U := ∑ i, u i ^ 2 * tan (t * a i) ^ 2
  have e : P * (dot u u - V ^ 2 + U) - exp (-t ^ 2 / 2) * dot u u =
      (P - exp (-t ^ 2 / 2)) * dot u u + P * (-V ^ 2 + U) := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hu]; gcongr
  · rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hP).trans ((abs_add_le _ _).trans (add_le_add ?_ ?_))
    · rw [abs_neg, abs_pow]; gcongr
    · rwa [abs_of_nonneg b2']

theorem sqM_tendsto {n : ℕ → ℕ} (a u : ∀ m, Fin (n m) → ℝ) (h : ℕ → ℝ) {M : ℝ} (t : ℝ)
    (ha : ∀ m, ∑ i, a m i ^ 2 = 1) (hu : ∀ m, dot (u m) (u m) ≤ M) (hh : ∀ m i, |a m i| ≤ h m)
    (h0 : Tendsto h atTop (𝓝 0)) (ho : Tendsto (fun m => dot (u m) (a m)) atTop (𝓝 0)) :
    Tendsto (fun m => sqM (a m) (u m) t - exp (-t ^ 2 / 2) * dot (u m) (u m)) atTop (𝓝 0) := by
  have hth : Tendsto (fun m => |t| * h m) atTop (𝓝 0) := by simpa using h0.const_mul |t|
  have hP : Tendsto (fun m => ∏ k, cos (t * a m k) - exp (-t ^ 2 / 2)) atTop (𝓝 0) := by
    have hdot (m : ℕ) : dot (t • a m) (t • a m) = t ^ 2 := by
      rw [dot_smul_left, dot_smul_right, dot_self_eq, ha]; ring
    have k := cos_prod n (fun m => t • a m) (fun m => 0) (t ^ 2)
      (fun m => (hdot m).le)
      (fun m => by simp [sq_nonneg])
      (fun ε hε => (hth.eventually (ge_mem_nhds hε)).mono fun m hm i => by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact (mul_le_mul_of_nonneg_left (hh m i) (abs_nonneg t)).trans hm)
      (by simp)
    refine k.congr fun m => ?_
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, add_zero, cos_zero, prod_const_one, mul_one,
      hdot, neg_div]
  have lim : Tendsto (fun m => |∏ k, cos (t * a m k) - exp (-t ^ 2 / 2)| * M +
      ((|t| * |dot (u m) (a m)| + √M * (2 * |t| * (|t| * h m) ^ 2)) ^ 2 + 9 * (|t| * h m) ^ 2 * M))
      atTop (𝓝 0) := by
    have := (hP.abs.mul_const M).add ((((ho.abs.const_mul |t|).add
      (((hth.pow 2).const_mul (2 * |t|)).const_mul √M)).pow 2).add
        (((hth.pow 2).const_mul 9).mul_const M))
    simpa using this
  refine squeeze_zero_norm' ((hth.eventually (ge_mem_nhds one_pos)).mono fun m hm => ?_) lim
  exact sqM_close (a m) (u m) (ha m) (hu m) (hh m) hm

end
end Halfspace.Noise.Cross
