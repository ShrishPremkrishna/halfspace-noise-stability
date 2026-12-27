import Noise.RoundPairRef

/-! The cost of changing the first sign test. On every even slice, whenever
the test is nonzero the reference margin is at least t. Use the relative
error before rescaling, so there is no lower bound required on t. -/
namespace Halfspace.Noise.Round.PairForm
open Real Filter Finset Topology
noncomputable section

variable {n : ℕ → ℕ} {s : EndSeq n} {d : Data s} {p : PairData d} (c : PairForm p)

def e (m : ℕ) := p.w m - c.v m

lemma margin (m : ℕ) {j : ℤ} (hj : j % 2 = 0) (x : Cube (n m)) (hu : lin (c.u m) x ≠ 0) :
    c.t m ≤ |(j : ℝ) + lin (c.v m) x| := by
  rw [v, lin_smul]
  by_cases hj0 : j = 0
  · rw [hj0, Int.cast_zero, zero_add, abs_mul, abs_of_pos (c.pos m)]
    rcases (pair_vals (c.pair m) x).resolve_left hu with h|h <;>
      rw [h] <;> norm_num <;> linarith [c.pos m]
  obtain ⟨h1,h2⟩ := pair_big hj hj0 (c.pos m) (c.bound m) (pair_vals (c.pair m) x)
  linarith [c.bound m]

def diff (m : ℕ) (j : ℤ) (x : Cube (n m)) :=
  lin (c.z m) x * (Real.sign (j + lin (p.w m) x) - Real.sign j) -
  lin (c.z m) x * (Real.sign (j + lin (c.v m) x) - Real.sign j)

lemma diff_bound (m : ℕ) {j : ℤ} (hj : j % 2 = 0) (x : Cube (n m)) :
    |c.diff m j x| ≤ 2 * p.η m * (|lin (c.z m) x| * (1 + lin (hat (c.e m)) x ^ 2)) := by
  have hp := p.pos m
  rw [diff, ← mul_sub, sub_sub_sub_cancel_right, abs_mul]
  by_cases hu : lin (c.u m) x = 0
  · rw [z, hat, lin_smul, hu, mul_zero, abs_zero, zero_mul]
    positivity
  let L := (j : ℝ) + lin (c.v m) x
  have eq : (j : ℝ) + lin (p.w m) x = L + lin (c.e m) x := by
    rw [e, lin_sub]; unfold L; ring
  rw [eq]
  rcases lt_or_ge |lin (c.e m) x| |L| with h|h
  · rw [sign_same h, sub_self, abs_zero, mul_zero]; positivity
  have ht := c.pos m
  have he : √(dot (c.e m) (c.e m)) ≤ p.η m * c.t m :=
    (sqrt_le_left (mul_nonneg hp.le ht.le)).mpr (c.err m)
  have h1 : 1 ≤ p.η m * |lin (hat (c.e m)) x| := by
    have h2 := (c.margin m hj x hu).trans h
    rw [lin_hat (c.e m), abs_mul, abs_of_nonneg (sqrt_nonneg _)] at h2
    apply le_of_mul_le_mul_right _ ht
    rw [one_mul, mul_right_comm]
    exact h2.trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
  have h3 : 1 ≤ p.η m * (1 + lin (hat (c.e m)) x ^ 2) := by
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    generalize lin (hat (c.e m)) x = y
    nlinarith [sq_nonneg (|y|-1), sq_abs y]
  rw [mul_left_comm (2 * p.η m), mul_assoc 2]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
  linarith only [h3, abs_sign_le (L + lin (c.e m) x), abs_sign_le L]

lemma diff_zero (q : EndCut) :
    Tendsto (fun m => √(p.L.N m) * (s.proj q c.z m - c.ref q c.z m)) atTop (𝓝 0) := by
  have hz (m) := (c.z_unit m).le
  have hd : Dominated p.L c.diff :=
    (Many.sign_dom p.L hz (Eventually.of_forall c.w_bound)).sub
      (Many.sign_dom p.L hz (Eventually.of_forall c.v_bound))
  let f := fun m x => s.res q m x * lin (c.z m) x -
    lin (c.z m) x * (Real.sign (lin (p.L.kr m + c.v m) x) - s.smooth q m x)
  have hf (m) : s.proj q c.z m - c.ref q c.z m = Ex (f m) := by rw [EndSeq.proj, ref, ← Ex_sub]
  simp_rw [hf]
  refine hd.negligible f (Eventually.of_forall fun m x j hj => ?_) fun j hj => ?_
  · unfold diff f
    rw [EndSeq.res, EndSeq.f, EndSeq.S, p.eq, lin_smul, sign_smul (d.pos m),
      lin_add, lin_add, hj]; ring
  rw [p.even] at hj
  obtain ⟨C,_,hc⟩ := Many.major_prod p.L hz (Eventually.of_forall fun m => hat_self_le (c.e m))
  refine squeeze_zero_norm' ?_ (show Tendsto (fun m => 2 * p.η m * C) atTop (𝓝 0)
    by simpa using (p.zero.const_mul 2).mul_const C)
  filter_upwards [hc] with m hm
  have h := p.L.onSlice_le m j (c.diff_bound m hj)
  rw [WeakLat.onSlice_mul] at h
  rw [norm_eq_abs]
  exact h.trans (mul_le_mul_of_nonneg_left (hm.2 j) (mul_nonneg zero_le_two (p.pos m).le))

lemma target_bound (m) : |c.target m| ≤ 1 := by
  rw [target, abs_div, abs_of_pos (by positivity : (0 : ℝ) < √2),
    div_le_iff₀ (by positivity), one_mul]
  have h : 1 ≤ √2 := by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num
  exact le_trans (abs_le.mpr (by constructor <;> linarith [c.pos m, c.bound m])) h

lemma z_limit (q : EndCut) :
    Tendsto (fun m => d.pr q c.z m - c.target m) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m => (1 - √(p.L.N m) * d.ρ m) * (k0 * c.target m)) atTop (𝓝 0) := by
    have h := p.root.const_sub 1
    rw [sub_self] at h
    refine h.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := k0) ?_)
    filter_upwards with m
    rw [Function.comp_apply, norm_eq_abs, abs_mul, abs_of_pos k0_pos]
    exact mul_le_of_le_one_right k0_pos.le (c.target_bound m)
  have h := ((((c.diff_zero q).add (c.z_ref q)).add h0).div (p.root.const_mul k0)
    (mul_ne_zero k0_pos.ne' one_ne_zero))
  rw [add_zero, add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [p.L.N_pos] with m hm
  have := d.pos m
  have := k0_pos
  rw [Pi.div_apply, Data.pr]
  field_simp
  ring

end
end Halfspace.Noise.Round.PairForm
