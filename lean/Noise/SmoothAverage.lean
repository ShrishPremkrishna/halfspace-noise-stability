import Noise.SmoothLocal

/-! Average the conditional comparison. The quadratic cost uses the exact
Bernoulli variance. Only the fourth moment term needs E |V| ≤ d. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Finset MeasureTheory Topology
noncomputable section
variable {N : ℕ} {n : ℕ → ℕ}

theorem mask_abs_mean (u : Fin N → ℝ) (I : Cube N) {d : ℝ} (hd : 0 < d) :
    Ex (fun x => |lin (maskVec u I) x|) ≤ d + q u I / d := by
  have h (x : Cube N) : |lin (maskVec u I) x| ≤ d + lin (maskVec u I) x ^ 2 / d := by
    rw [← sub_le_iff_le_add', le_div_iff₀ hd]
    nlinarith [sq_nonneg (|lin (maskVec u I) x| - d), sq_abs (lin (maskVec u I) x),
      mul_nonneg (abs_nonneg (lin (maskVec u I) x)) hd.le]
  refine (Ex_mono h).trans_eq ?_
  rw [Ex_add, Ex_const, Ex_div, Ex_sq, dot_self_eq]
  rfl

theorem mask_majorant (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    {b d C : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hb : b ≤ d) (hC : 0 < C)
    (I : Cube N) (h : ∀ v, |transferError u b d I v| ≤
        C * ((∑ i, u i ^ 4) * (b + |v|) + (q u I - d ^ 2) ^ 2 * (1 + (b + |v|)))) :
    |Ex (fun x => transferError u b d I (lin (maskVec u I) x))| ≤
      C * ((∑ i, u i ^ 4) * (2 * d + q u I / d) + (q u I - d ^ 2) ^ 2 * 4) := by
  refine ((abs_Ex_le _).trans (Ex_mono fun x => h (lin (maskVec u I) x))).trans ?_
  simp only [Ex_mul_left, Ex_add, Ex_const]
  have h₁ := mask_abs_mean u I hd
  have h₂ := mask_abs_mean u I one_pos
  rw [div_one] at h₂
  have h₃ := (q_bounds u hu I).2
  gcongr C * (_ * ?_ + _ * ?_) <;> linarith

theorem sum_majorant (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    {d C : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 < C) :
    (∑ I, maskWeight d I *
      (C * ((∑ i, u i ^ 4) * (2 * d + q u I / d) + (q u I - d ^ 2) ^ 2 * 4))) ≤
      7 * C * d * (∑ i, u i ^ 4) := by
  let B := ∑ i, u i ^ 4
  have h (I : Cube N) : maskWeight d I *
      (C * (B * (2 * d + q u I / d) + (q u I - d ^ 2) ^ 2 * 4)) =
        C * (B * (maskWeight d I * (2 * d) + maskWeight d I * q u I / d) +
        maskWeight d I * (q u I - d ^ 2) ^ 2 * 4) := by ring
  change (∑ I, maskWeight d I * (C * (B * _ + _))) ≤ _
  simp only [h, ← mul_sum, ← sum_mul, sum_add_distrib, ← sum_div, maskWeight_total,
    q_mean u hu, q_variance u d hu, one_mul, show d ^ 2 / d = d by field_simp]
  have hs : d ^ 2 * (1 - d ^ 2) ≤ d := by
    nlinarith [sq_nonneg (d ^ 2)]
  have hB : 0 ≤ B := sum_nonneg fun _ _ => by positivity
  change C * (B * (2 * d + d) + d ^ 2 * (1 - d ^ 2) * B * 4) ≤ 7 * C * d * B
  linarith [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs hB) hC.le]

theorem approx_beta (s : EndSeq n) {f g : ℕ → ℝ} (C : ℝ)
    (h : ∀ᶠ m in atTop, |f m - g m| ≤ C * s.d m * s.β m) : s.Approx f g := by
  have hl : Tendsto (fun m => C * (s.β m / s.ell m)) atTop (𝓝 0) := by
    simpa using s.beta_small.const_mul C
  refine squeeze_zero_norm' ?_ hl
  filter_upwards [h] with m hm
  rw [norm_eq_abs, abs_div, abs_of_pos (s.scale_pos m), div_le_iff₀ (s.scale_pos m)]
  refine hm.trans_eq ?_
  have he := s.ell_pos m
  unfold EndSeq.scale
  field_simp

theorem standard_range (s : EndSeq n) :
    ∀ᶠ m in atTop, s.d m ^ 2 ≤ 1 / 16 ∧ 5 / 8 ≤ endMass (s.a m) (2 * s.b m) := by
  filter_upwards [(s.d_zero.pow 2).eventually (ge_mem_nhds (by norm_num : (0:ℝ)^2 < 1/16)),
    s.ell_zero.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with m hd he
  exact ⟨hd, by linarith [s.small_mass m]⟩

theorem unflipped_comparison : UnflippedComparison := by
  intro n s
  obtain ⟨C, hC, h⟩ := transfer_uniform
  apply approx_beta s (7 * C)
  filter_upwards [standard_range s] with m hm
  have hd := s.d_pos m
  have hd1 : s.d m ≤ 1 := by nlinarith [hm.1]
  have hb : s.b m ≤ s.d m := mul_le_of_le_one_right hd.le (sqrt_le_one.mpr (s.ell_le m))
  change |stab (1 - 2 * s.d m ^ 2) (fun x => g (lin (s.a m) x / s.b m)) - _| ≤ _
  rw [mask_pair, average, average, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans (sum_majorant
    (s.a m) (s.unit m) hd hd1 hC))
  intro I _
  rw [← mul_sub, abs_mul, abs_of_nonneg (maskWeight_nonneg (by linarith [hm.1]) I), ← Ex_sub]
  exact mul_le_mul_of_nonneg_left
    (mask_majorant (s.a m) (s.unit m) hd hd1 hb hC I
      (h _ (s.unit m) _ _ (s.b_pos m) hm.1 hm.2 I))
    (maskWeight_nonneg (by linarith [hm.1]) I)

end
end Halfspace.Noise.Smoothing
