import Noise.RoundDom
import Noise.RoundSelect
import Half.Majorant

/-! Apply the slice rule to the continuous weighted residual. -/

namespace Halfspace.Noise.Round
open Real Filter Topology Finset
noncomputable section
variable {n : ℕ → ℕ} {s : EndSeq n} (q : EndCut)

lemma uniform_scale {f : ℝ → ℝ} (h : Decay f) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ≥ a, ∀ x, |f (r*x)| * (1 + x ^ 2) ≤ C := by
  obtain ⟨C,hC,h⟩ := h.scale ha
  refine ⟨C,hC,fun r hr x => ?_⟩
  have he : a * (r / a * x) = r * x := by field_simp
  have hh := h (r / a * x)
  simp only [he] at hh
  refine le_trans ?_ hh
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ ((one_le_div ha).mpr hr)))) (abs_nonneg _)

lemma shift_weight {F : ℝ → ℝ} {C : ℝ} (h : ∀ x, |F x| * (1+x^2) ≤ C) (j y : ℝ) :
    |F (j+y)| * (1 + j^2) ≤ C * (2 + 2 * y^2) := by
  calc
    _ ≤ |F (j+y)| * ((1 + (j+y)^2) * (2 + 2 * y^2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      nlinarith [sq_nonneg (j + 2*y), sq_nonneg ((j+y)*y)]
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h _) (by positivity)

lemma affine_sq (a b y : ℝ) : (a + b*y)^2 ≤ (2*a^2 + 2*b^2) * (1 + y^2) := by
  nlinarith [sq_nonneg (a-b*y), sq_nonneg (a*y), sq_nonneg b]

namespace Data
variable (d : Data s)

def scaleR (m : ℕ) := d.ρ m / s.b m
def deficit (m : ℕ) := Ex (fun x => sd d.L.p (lin (d.w m) x) ^ 2)
def Wtest (q : EndCut) (m : ℕ) (j : ℤ) (x : Cube (n m)) :=
  W₀ q (d.scaleR m) (j + lin (d.w m) x)

lemma r_pos (m : ℕ) : 0 < d.scaleR m := div_pos (d.pos m) (s.b_pos m)

lemma r_bounds : ∀ᶠ m in atTop, d.ratio / 2 ≤ d.scaleR m ∧ d.scaleR m ≤ 2 :=
  (d.scale.eventually (le_mem_nhds (half_lt_self d.lpos))).and
    (d.scale.eventually_le_const (by linarith [d.le_one] : d.ratio < 2))

lemma S_eq (m : ℕ) (x : Cube (n m)) :
    s.S m x = d.ρ m * (lin (d.L.kr m) x + lin (d.w m) x) := by
  rw [EndSeq.S, d.eq m, lin_smul, lin_add]

lemma res_eq (m : ℕ) (x : Cube (n m)) :
    s.res q m x = D₀ q (d.scaleR m) (lin (d.L.kr m) x + lin (d.w m) x) := by
  rw [EndSeq.res, EndSeq.f, EndSeq.smooth, d.S_eq, sign_smul (d.pos m), D₀, scaleR, div_mul_eq_mul_div]

lemma Wdom : Dominated d.L (d.Wtest q) := by
  obtain ⟨C,hC,h⟩ := uniform_scale (decay_w q) (half_pos d.lpos)
  let a := d.ratio / 2
  have ha : 0 < a := half_pos d.lpos
  have hw := Major.quartic d.L d.w (Eventually.of_forall d.norm)
  refine ⟨_, hw.mul (show 0 < 4 * (a⁻¹ * C) by positivity), ?_⟩
  filter_upwards [d.r_bounds] with m hm j x
  have h1 (z) : |W₀ q (d.scaleR m) z| * (1 + z^2) ≤ a⁻¹ * C := by
    rw [W₀_scale q (d.r_pos m), abs_mul, abs_of_pos (inv_pos.mpr (d.r_pos m)), mul_assoc]
    exact mul_le_mul (one_div_le_one_div_of_le ha hm.1 |>.trans_eq (one_div _)
      |>.trans' (one_div _).symm.le) (h _ hm.1 z) (by positivity) (by positivity)
  refine (shift_weight h1 j (lin (d.w m) x)).trans ?_
  rw [mul_comm (4 : ℝ), mul_assoc (a⁻¹ * C) 4]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [sq_nonneg (lin (d.w m) x ^ 2 - 1)]

lemma Wmatch : Match d.L (d.Wtest q) := by
  let B := d.R + 1
  have hB : 0 < B := by unfold B; linarith [d.rpos]
  let v := fun m => B⁻¹ • d.w m
  have hv (m) : dot (v m) (v m) ≤ 1 := by
    unfold v
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, inv_pow,
      inv_mul_le_iff₀ (by positivity), mul_one]
    unfold B
    nlinarith [d.norm m, d.rpos]
  have ho : Tendsto (fun m => dot (v m) (d.L.kr m) / √(d.L.N m)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (d.L.sqrtN_top.const_div_atTop (B⁻¹ * d.R^2))
    have h := d.perp m
    rw [dot_add_right] at h
    unfold v
    rw [norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _), dot_smul_left,
      show dot (d.w m) (d.L.kr m) = - dot (d.w m) (d.w m) by linarith,
      abs_mul, abs_neg, abs_of_nonneg (dot_self_nonneg _), abs_of_pos (inv_pos.mpr hB)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (d.norm m) (by positivity)) (sqrt_nonneg _)
  refine match_of_good _ fun j _ => ?_
  let F := fun y => W₀ q d.ratio (j + B * y)
  have hc : Continuous F := (W₀_cont q d.lpos).comp (by fun_prop)
  obtain ⟨C,hC,h⟩ := W₀_decay q d.lpos
  have hF (y) : |F y| ≤ C * (1 + |y|) := by
    refine le_trans ?_ (le_mul_of_one_le_right hC.le (le_add_of_nonneg_right (abs_nonneg _)))
    exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans (h _)
  have hg := good_continuous d.L v hv ho (M := 0) (A := fun _ => ∅) (by simp) F hc hC hF
  obtain ⟨K,hK,hk⟩ := q.lip
  have he := (((d.scale.sub_const d.ratio).abs.const_mul K).mul_const
    (2 * (j : ℝ)^2 + 2 * B^2))
  rw [sub_self, abs_zero, mul_zero, zero_mul] at he
  refine good_approx d.L v hv hg he (Eventually.of_forall fun m x => ?_)
  let y := lin (v m) x
  have e : lin (d.w m) x = B * y := by unfold y v; rw [lin_smul]; field_simp
  let z := (j : ℝ) + B * y
  unfold Wtest F
  rw [e, W₀, W₀, D₀, D₀, ← mul_sub, sub_sub_sub_cancel_left, abs_mul, abs_sub_comm]
  change |z| * |q.g (d.scaleR m * z) - q.g (d.ratio * z)| ≤ _
  refine (mul_le_mul_of_nonneg_left (hk _ _) (abs_nonneg z)).trans ?_
  rw [← sub_mul, abs_mul]
  calc
    _ = K * |d.scaleR m - d.ratio| * z ^ 2 := by rw [← sq_abs z]; ring
    _ ≤ _ := by
      rw [mul_assoc (K * _)]
      exact mul_le_mul_of_nonneg_left (affine_sq _ _ _) (by positivity)

lemma res_wave :
    Tendsto (fun m => √(d.L.N m) * (Ex (fun x => s.res q m x * s.S m x) / d.ρ m) -
      k0 * (1/6 - d.deficit m / 2)) atTop (𝓝 0) := by
  let f := fun m x => s.res q m x * s.S m x / d.ρ m
  let g := fun m x => 1/6 - sd d.L.p (lin (d.w m) x) ^ 2 / 2
  have h := (d.Wdom q).sum (d.Wmatch q) f g
    (Eventually.of_forall fun m x j hj => by
      unfold Wtest W₀ f
      rw [d.res_eq, d.S_eq, hj]
      have := d.pos m
      field_simp)
    (d.r_bounds.mono fun m hm x => weighted_sum q (d.r_pos m) hm.2 d.L.p _)
  simpa only [g, f, Ex_div, Ex_sub, Ex_const, deficit] using h

lemma deficit_mem (m : ℕ) : d.deficit m ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Ex_nonneg fun _ => sq_nonneg _, ?_⟩
  exact (Ex_mono fun x => pow_le_one₀ (sd_nonneg _ _) (sd_le_one _ _) (n := 2)).trans_eq
    (Ex_const (n := n m) 1)

lemma res_limit :
    Tendsto (fun m => Ex (fun x => s.res q m x * s.S m x) / d.ρ m ^ 2 -
      k0 * (1/6 - d.deficit m / 2)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun m => (1 - √(d.L.N m) * d.ρ m) * (k0 * (1/6 - d.deficit m / 2)))
      atTop (𝓝 0) := by
    have h := d.root.const_sub 1
    rw [sub_self] at h
    refine h.zero_mul_isBoundedUnder_le (isBoundedUnder_of_eventually_le (a := k0) ?_)
    filter_upwards with m
    rw [Function.comp_apply, norm_eq_abs, abs_mul, abs_of_pos k0_pos]
    refine mul_le_of_le_one_right k0_pos.le (abs_le.mpr ?_)
    constructor <;> linarith [(d.deficit_mem m).1, (d.deficit_mem m).2]
  have h := ((d.res_wave q).add h0).div d.root one_ne_zero
  rw [add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [d.L.N_pos] with m hm
  simp only [Pi.div_apply]
  have := d.pos m
  field_simp
  ring

end Data
end
end Halfspace.Noise.Round
