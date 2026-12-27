import Noise.RoundShort
import Noise.RoundLong

/-! Stability of the short even case from the single projection in (8.1). -/
namespace Halfspace.Noise.Round.Short
open Real Filter Finset Topology

variable {n : ℕ → ℕ} {s : EndSeq n} (d : Data s) {q : EndCut}

lemma projection (q : EndCut) (hp : d.L.p = 0) {t : ℝ} (ht : Tendsto (σ d) atTop (𝓝 t))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m in atTop, mean d m - σ d m - ε ≤ (√(d.L.N m) * d.ρ m) * d.pr q (z d) m := by
  have hκ := k0_pos
  have he : -(k0 * ε / 2) < 0 := by exact neg_lt_zero.mpr (by positivity)
  filter_upwards [nz d hp, (wave d q hp ht).eventually (le_mem_nhds he),
    (ties d hp).eventually (le_mem_nhds he)] with m hn hw htie
  have hl : Ex (fun x => lin (z d m) x * (Real.sign (lin (d.L.kr m) x) - s.smooth q m x)) +
      Ex (fun x => |lin (z d m) x| * (if lin (d.L.kr m) x = 0 then 1 else 0)) ≤
      s.proj q (z d) m := by
    rw [← Ex_add]
    refine Ex_mono fun x => ?_
    have hs := s.strict m x
    rw [d.eq, lin_smul] at hs
    have hi := tie_hat (d.L.kr m) hn x (right_ne_zero_of_mul hs)
    unfold EndSeq.res EndSeq.f EndSeq.S z
    rw [d.eq, lin_smul, sign_smul (d.pos m)]
    linarith only [hi]
  rw [Data.pr, ← mul_div_assoc, le_div_iff₀ (mul_pos hκ (d.pos m))]
  have he' : k0 * (mean d m - σ d m - ε) ≤ √(d.L.N m) * s.proj q (z d) m := by
    linarith only [hw, htie, mul_le_mul_of_nonneg_left hl (sqrt_nonneg (d.L.N m))]
  linarith only [mul_le_mul_of_nonneg_right he' (d.pos m).le]

lemma deficit (hp : d.L.p = 0) (m : ℕ) :
    d.deficit m ≤ σ d m ^ 2 + 1 - 2 * σ d m * mean d m := by
  have h (x) : sd 0 (lin (d.w m) x) ^ 2 ≤ lin (d.w m) x ^ 2 + 1 -
      2 * σ d m * |lin (z d m) x| := by
    have h := H_ge_abs (lin (d.w m) x)
    rw [H_zero_eq] at h
    have he : |lin (d.w m) x| = σ d m * |lin (z d m) x| := by
      rw [lin_hat (d.w m), abs_mul, abs_of_nonneg (sqrt_nonneg _)]; rfl
    rw [he] at h
    linarith
  have hh := Ex_mono h
  rw [Ex_sub, Ex_add, Ex_sq, Ex_const, Ex_mul_left] at hh
  rw [Data.deficit, hp, show σ d m ^ 2 = dot (d.w m) (d.w m) from sq_sqrt (dot_self_nonneg _)]
  exact hh

lemma square_estimate {r p x ε : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (hε : 0 < ε)
    (hr : r^2 ≤ 1+ε) (hp : x - ε ≤ r*p) : x^2 ≤ p^2 + 3*ε := by
  have h := mul_le_mul_of_nonneg_right hr (sq_nonneg x)
  have hx2 : x^2 ≤ 1 := pow_le_one₀ hx hx'
  linarith only [sq_nonneg (p-r*x), h, mul_le_mul_of_nonneg_left hp hx,
    mul_le_mul_of_nonneg_left hx' hε.le, mul_le_mul_of_nonneg_left hx2 hε.le]

lemma almost (h : Inputs q) (hp : d.L.p = 0) {t : ℝ} (ht : Tendsto (σ d) atTop (𝓝 t))
    (hs : ∀ m, dot (d.w m) (d.w m) ≤ 1/2) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m in atTop, mean d m ^ 2 ≤ 1/2 + c := by
  have hε : 0 < c/4 := by positivity
  filter_upwards [nz d hp, d.one_test h (test d hp) hε, projection d q hp ht hε,
    (d.root.pow 2).eventually_le_const (show (1:ℝ)^2 < 1+c/4 by linarith)] with m hn h1 h2 h3
  have he : dot (z d m) (z d m) = 1 := hat_self hn
  have hm : 1 / √2 ≤ mean d m := by simpa only [mean, he, sqrt_one] using szarek (z d m)
  have hm' : mean d m ≤ 1 := by simpa only [mean, he, sqrt_one] using Ex_abs_le (z d m)
  have hσ : σ d m ≤ 1 / √2 := by
    simpa only [σ, sqrt_div zero_le_one, sqrt_one] using sqrt_le_sqrt (hs m)
  have h4 := square_estimate (sub_nonneg.mpr (hσ.trans hm))
    (sub_le_self _ (show 0 ≤ σ d m from sqrt_nonneg _) |>.trans hm') hε h3 h2
  linarith only [h1, h4, deficit d hp m]

theorem stable (h : Inputs q) (hp : d.L.p = 0) {t : ℝ} (ht : Tendsto (σ d) atTop (𝓝 t))
    (hs : ∀ m, dot (d.w m) (d.w m) ≤ 1/2) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ m in atTop, CaseI η d.L.p (d.w m) := by
  obtain ⟨c,hc,hst⟩ := szarek_stable (η^2/8) (by positivity)
  filter_upwards [nz d hp, almost d h hp ht hs hc] with m hn hm
  have hm' : mean d m ≤ 1 / √2 + c := by
    refine (abs_le_of_sq_le_sq' (hm.trans ?_) (by positivity)).2
    have e1 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, sq_sqrt (by norm_num)]; norm_num
    have e2 : 1 / 2 ≤ 1 / √2 := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      rw [sqrt_le_left (by norm_num)]; norm_num
    nlinarith
  obtain ⟨i,j,hij,hi,hj⟩ := hst _ (z d m) (hat_self hn) hm'
  have e (i) : z d m i ^ 2 = d.w m i ^ 2 / dot (d.w m) (d.w m) := by
    rw [z, hat, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, sq_sqrt (dot_self_nonneg _),
      ← div_eq_inv_mul]
  rw [e] at hi hj
  rw [hp]
  exact caseI_of_stable hη (sqrt_pos.mp (hat_pos hn)) (hs m) hij
    (by linarith [(abs_le.mp hi).1]) (by linarith [(abs_le.mp hj).1])

end Halfspace.Noise.Round.Short
