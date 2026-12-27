import Noise.RoundPairData

/-! The reference sign against either test on the even lattice. -/
namespace Halfspace.Noise.Round.PairForm
open Real Filter Finset Topology
noncomputable section

variable {n : ℕ → ℕ} {s : EndSeq n} {d : Data s} {p : PairData d} (c : PairForm p)

lemma z_unit (m) : dot (c.z m) (c.z m) = 1 := by
  apply hat_self
  intro h
  have hh := (c.pair m).dot_self
  rw [h, dot_zero_left] at hh
  norm_num at hh

lemma z_test : s.Test c.z := by
  refine ⟨tendsto_const_nhds.congr fun m => (c.z_unit m).symm, ?_⟩
  have h : Tendsto (fun m => dot (s.a m) (c.u m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (show Tendsto (fun m => 2 * s.h m) atTop (𝓝 0)
      by simpa using s.h_zero.const_mul 2)
    rw [norm_eq_abs]
    exact (c.pair m).abs_dot_le (s.le m)
  simpa only [z, hat_dot, (c.pair _).dot_self, dot_comm (c.u _) (s.a _), mul_zero] using
    h.const_mul (√2)⁻¹

lemma z_orth : Tendsto (fun m => dot (c.z m) (p.L.kr m) / √(p.L.N m)) atTop (𝓝 0) := by
  have h : Tendsto (fun m => dot (p.L.kr m) (c.u m) / √(p.L.N m)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [p.L.entry_small (ε/4) (by positivity), p.L.N_pos] with m hm hN
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (sqrt_pos.mpr hN),
      div_lt_iff₀ (sqrt_pos.mpr hN)]
    have hh := (c.pair m).abs_dot_le hm
    nlinarith [mul_pos hε (sqrt_pos.mpr hN)]
  simpa only [z, hat_dot, (c.pair _).dot_self, dot_comm (c.u _) (p.L.kr _),
    mul_div_assoc, mul_zero] using h.const_mul (√2)⁻¹

lemma y_orth : Tendsto (fun m => dot (c.y m) (p.L.kr m) / √(p.L.N m)) atTop (𝓝 0) := by
  simp only [y, hat_dot, c.bk, mul_zero, zero_div]
  exact tendsto_const_nhds

lemma y_a : Tendsto (fun m => dot (c.y m) (s.a m)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun m => ?_) (show Tendsto (fun m => d.ρ m * √4) atTop (𝓝 0)
    by simpa using d.zero.mul_const (√4))
  have hk : dot (c.y m) (p.L.kr m) = 0 := by rw [y, hat_dot, c.bk, mul_zero]
  rw [norm_eq_abs, p.eq, dot_smul_right, dot_add_right, hk, zero_add,
    abs_mul, abs_of_pos (d.pos m)]
  refine mul_le_mul_of_nonneg_left ((abs_dot_le _ _).trans ?_) (d.pos m).le
  have hy : √(dot (c.y m) (c.y m)) ≤ 1 := by simpa [y] using sqrt_le_sqrt (hat_self_le (c.b m))
  exact (mul_le_of_le_one_left (sqrt_nonneg _) hy).trans (sqrt_le_sqrt (c.w_bound m))

lemma pair_sum (q : EndCut) {r t U : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (ht : 0 < t) (ht' : t ≤ 3/5) (hU : U = 0 ∨ U = 2 ∨ U = -2) :
    HasSum (fun l => D₀ q r (J 0 l + t * U)) ((1/2-t) * U) := by
  rw [show (1/2-t) * U = U/2 + -(t*U) by ring]
  refine ((hasSum_ite_eq (0 : ℤ) (U/2)).add (base_sum q hr hr' (t*U))).congr_fun fun l => ?_
  have hj : J 0 l % 2 = 0 := J_mod 0 l
  rw [D₀, sign_shift hj ht ht' hU, base]
  have he : (J 0 l : ℝ) = 2 * l := by simp [J]
  rw [he, add_comm (t*U)]
  by_cases hl : l = 0
  · simp [hl]; ring
  · have hne : 2 * (l : ℝ) ≠ 0 := mul_ne_zero two_ne_zero (by exact_mod_cast hl)
    simp [hl, hne]

def ref (q : EndCut) (a : ∀ m, Fin (n m) → ℝ) (m : ℕ) :=
  Ex (fun x => lin (a m) x * (Real.sign (lin (p.L.kr m + c.v m) x) - s.smooth q m x))

lemma ref_limit (q : EndCut) (a : ∀ m, Fin (n m) → ℝ) (ha : ∀ m, dot (a m) (a m) ≤ 1)
    (ho : Tendsto (fun m => dot (a m) (p.L.kr m) / √(p.L.N m)) atTop (𝓝 0)) :
    Tendsto (fun m => √(p.L.N m) * c.ref q a m -
      k0 * ((1/2-c.t m) * dot (a m) (c.u m))) atTop (𝓝 0) := by
  choose A hA hs using fun m => pair_support (c.pair m)
  have hv := Eventually.of_forall (f := atTop) c.v_bound
  have h₁ := Many.ref_sum q d p.L ha ho hA hv (fun m i hi => by simp [v, hs m i hi])
    (fun m x => (1/2-c.t m) * lin (c.u m) x)
    (d.r_bounds.mono fun m hr x => by
      rw [p.even, v, lin_smul]
      exact pair_sum q (d.r_pos m) hr.2 (c.pos m) (c.bound m) (pair_vals (c.pair m) x))
  have h₂ := Many.smooth_diff q d p.L ha hv (Eventually.of_forall c.w_bound) c.err_zero
  rw [← add_zero (0 : ℝ)]
  refine (h₁.add h₂).congr fun m => ?_
  have e : Ex (fun x => lin (a m) x * ((1/2-c.t m) * lin (c.u m) x)) =
      (1/2-c.t m) * dot (a m) (c.u m) := by
    rw [← Ex_lin_mul, ← Ex_mul_left]
    exact Ex_congr fun x => mul_left_comm _ _ _
  rw [e, sub_add_eq_add_sub, ← mul_add, ← Ex_add]
  refine congrArg (fun r => √(p.L.N m) * r - _) (Ex_congr fun x => ?_)
  rw [EndSeq.smooth, EndSeq.S, p.eq, lin_smul, D₀, Data.scaleR,
    div_mul_eq_mul_div, div_mul_eq_mul_div]
  ring

lemma z_ref (q : EndCut) :
    Tendsto (fun m => √(p.L.N m) * c.ref q c.z m - k0 * c.target m) atTop (𝓝 0) := by
  refine (c.ref_limit q c.z (fun m => (c.z_unit m).le) c.z_orth).congr fun m => ?_
  rw [z, hat_dot, (c.pair m).dot_self, target]
  ring

lemma y_ref (q : EndCut) :
    Tendsto (fun m => √(p.L.N m) * c.ref q c.y m) atTop (𝓝 0) := by
  refine (c.ref_limit q c.y (fun _ => hat_self_le _) c.y_orth).congr fun m => ?_
  rw [y, hat_dot, c.bu, mul_zero, mul_zero, mul_zero, sub_zero]

end
end Halfspace.Noise.Round.PairForm
