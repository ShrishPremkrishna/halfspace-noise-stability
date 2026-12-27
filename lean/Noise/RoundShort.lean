import Noise.RoundMany

/-! On an even lattice, test with the normalized rounding error. The sign at
the unperturbed origin contributes the full first absolute moment. -/
namespace Halfspace.Noise.Round.Short
open Real Filter Finset Topology
noncomputable section

variable {n : ℕ → ℕ} {s : EndSeq n} (d : Data s) (q : EndCut)

def σ (m : ℕ) := √(dot (d.w m) (d.w m))
def z (m : ℕ) := hat (d.w m)
def mean (m : ℕ) := Ex fun x => |lin (z d m) x|

lemma bound (m : ℕ) : dot (z d m) (z d m) ≤ 1 := hat_self_le _

lemma perp (m : ℕ) : dot (z d m) (s.a m) = 0 := by
  rw [z, hat_dot, d.eq, dot_smul_right, d.perp, mul_zero, mul_zero]

lemma nz (hp : d.L.p = 0) : ∀ᶠ m in atTop, d.w m ≠ 0 := by
  have h : Match d.L (fun _ _ _ => 1) :=
    match_of_good _ fun _ _ => good_one _ (M := 0) (by simp)
  have h0 := h 0 (by simp [hp])
  filter_upwards [h0.eventually (lt_mem_nhds (neg_lt_zero.mpr k0_pos))] with m hm he
  have hn (x) : lin (d.L.kr m) x ≠ 0 := by
    have hs := s.strict m x
    rw [d.eq, he, add_zero, lin_smul] at hs
    exact right_ne_zero_of_mul hs
  simp [WeakLat.onSlice, hn, Ex_const] at hm

lemma test (hp : d.L.p = 0) : s.Test (z d) :=
  ⟨tendsto_const_nhds.congr' ((nz d hp).mono fun _ hm => (hat_self hm).symm),
    tendsto_const_nhds.congr fun m => (perp d m).symm⟩

lemma ties (hp : d.L.p = 0) :
    Tendsto (fun m => √(d.L.N m) * Ex (fun x => |lin (z d m) x| *
      (if lin (d.L.kr m) x = 0 then 1 else 0)) - k0 * mean d m) atTop (𝓝 0) := by
  have h : Match d.L (fun m _ x => |lin (z d m) x|) :=
    match_of_good _ fun _ _ => good_abs _ _ (bound d)
      (Many.perp_kr d (bound d) (perp d)) (M := 0) (by simp)
  simpa only [WeakLat.onSlice, Int.cast_zero, mean] using h 0 (by simp [hp])

def F (m : ℕ) (j : ℤ) (x : Cube (n m)) := lin (z d m) x *
  (Real.sign j - q.g (d.scaleR m * (j + lin (d.w m) x)))

lemma dom : Dominated d.L (F d q) := by
  have hw := Eventually.of_forall (f := atTop) d.norm
  have h := (Many.res_dom q d d.L (bound d) hw).sub (Many.sign_dom d.L (bound d) hw)
  convert h using 1
  funext m j x
  unfold F D₀
  ring

lemma growth (j r t : ℝ) :
    ∃ B > 0, ∀ y : ℝ, |y * (Real.sign j - q.g (r * (j + t*y)))| ≤ B * (1 + |y|) := by
  obtain ⟨C,hC,h⟩ := decay_res q
  refine ⟨C+2,by positivity,fun y => ?_⟩
  let x := r * (j + t*y)
  have h1 : |Real.sign x - q.g x| ≤ C :=
    (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans (h x)
  have h2 : |Real.sign j - q.g x| ≤ C + 2 := by
    refine (abs_sub_le _ (Real.sign x) _).trans ?_
    linarith [abs_sub (Real.sign j) (Real.sign x), abs_sign_le j, abs_sign_le x]
  rw [abs_mul, mul_comm]
  exact mul_le_mul h2 (by linarith) (abs_nonneg _) (by positivity)

lemma affine_error {K : ℝ} (hk : Lip q.g K) (hK : 0 < K) (a b c e j y : ℝ) :
    |y * (Real.sign j - q.g (a * (j + b*y))) - y * (Real.sign j - q.g (c * (j + e*y)))| ≤
    K * (|(c-a)*j| + |c*e-a*b|) * (1 + y^2) := by
  rw [← mul_sub, sub_sub_sub_cancel_left, abs_mul]
  refine (mul_le_mul_of_nonneg_left (hk _ _) (abs_nonneg _)).trans ?_
  rw [show c * (j + e*y) - a * (j + b*y) = (c-a)*j + (c*e-a*b)*y by ring]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (abs_add_le _ _) hK.le)
    (abs_nonneg y)).trans ?_
  rw [abs_mul (c*e-a*b)]
  have hy : |y| ≤ 1 + y^2 := by nlinarith [sq_abs y, sq_nonneg (|y|-1)]
  have h1 := mul_le_mul_of_nonneg_left hy (abs_nonneg ((c-a)*j))
  have h2 := mul_le_mul_of_nonneg_left (show |y| * |y| ≤ 1 + y^2 by
    rw [abs_mul_abs_self]; linarith) (abs_nonneg (c*e-a*b))
  linarith only [mul_le_mul_of_nonneg_left (add_le_add h1 h2) hK.le]

lemma matched {t : ℝ} (ht : Tendsto (σ d) atTop (𝓝 t)) : Match d.L (F d q) := by
  refine match_of_good _ fun j _ => ?_
  let G := fun y : ℝ => y * (Real.sign j - q.g (d.ratio * (j + t*y)))
  have hc : Continuous G := by have := g_cont q; unfold G; fun_prop
  obtain ⟨B,hB,hG⟩ := growth q j d.ratio t
  have hg := good_continuous d.L (z d) (bound d) (Many.perp_kr d (bound d) (perp d))
    (M := 0) (A := fun _ => ∅) (by simp) G hc hB hG
  obtain ⟨K,hK,hk⟩ := q.lip
  have he := ((((d.scale.const_sub d.ratio).mul_const (j : ℝ)).abs).add
    (((d.scale.mul ht).const_sub (d.ratio*t)).abs)).const_mul K
  simp only [sub_self, zero_mul, abs_zero, add_zero, mul_zero] at he
  refine good_approx d.L (z d) (bound d) hg he (Eventually.of_forall fun m x => ?_)
  unfold F G
  rw [lin_hat (d.w m)]
  exact affine_error q hk hK (d.scaleR m) (σ d m) d.ratio t j (lin (z d m) x)

lemma wave (hp : d.L.p = 0) {t : ℝ} (ht : Tendsto (σ d) atTop (𝓝 t)) :
    Tendsto (fun m => √(d.L.N m) * Ex (fun x => lin (z d m) x *
      (Real.sign (lin (d.L.kr m) x) - s.smooth q m x)) - k0 * (-σ d m)) atTop (𝓝 0) := by
  let g := fun m x => lin (z d m) x * (-lin (d.w m) x)
  have h := (dom d q).sum (matched d q ht)
    (fun m x => lin (z d m) x * (Real.sign (lin (d.L.kr m) x) - s.smooth q m x)) g
    (Eventually.of_forall fun m x j hj => by
      rw [F, EndSeq.smooth, d.S_eq, hj, Data.scaleR, div_mul_eq_mul_div])
    (d.r_bounds.mono fun m hm x => by
      refine ((base_sum q (d.r_pos m) hm.2 (lin (d.w m) x)).mul_left (lin (z d m) x)).congr_fun fun l => ?_
      simp [base, F, hp, J, add_comm])
  refine h.congr' ?_
  filter_upwards [nz d hp] with m hm
  have he : Ex (g m) = -σ d m := by
    have e (x) : g m x = -σ d m * lin (z d m) x ^ 2 := by
      unfold g
      rw [lin_hat (d.w m)]
      unfold σ z; ring
    rw [Ex_congr e, Ex_mul_left, Ex_sq, z, hat_self hm, mul_one]
  rw [he]

end
end Halfspace.Noise.Round.Short
