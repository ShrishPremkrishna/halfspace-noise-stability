import Noise.RoundSaw

/-! The continuous weighted sawtooth on one period, with its constant fixed by the first moment. -/

namespace Halfspace.Noise.Round
open Real Filter Topology MeasureTheory
noncomputable section
variable (q : EndCut) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2)

def W₀ (q : EndCut) (r x : ℝ) := x * D₀ q r x

include hr in
lemma W₀_scale (x : ℝ) : W₀ q r x = r⁻¹ * weighted q (r * x) := by
  rw [W₀, D₀, weighted, residual, sign_smul hr]
  field_simp

include hr in
lemma W₀_cont : Continuous (W₀ q r) := by
  rw [funext (W₀_scale q hr)]
  exact continuous_const.mul ((weighted_cont q).comp (continuous_const.mul continuous_id'))

include hr in
lemma W₀_decay : Decay (W₀ q r) := by
  rw [funext (W₀_scale q hr)]
  exact ((decay_w q).scale hr).mul _

lemma sign_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt Real.sign 0 x := by
  refine (hasDerivAt_const x (Real.sign x)).congr_of_eventuallyEq ?_
  rcases lt_or_gt_of_ne hx with h|h
  · filter_upwards [gt_mem_nhds h] with y hy
    rw [Real.sign_of_neg h, Real.sign_of_neg hy]
  · filter_upwards [lt_mem_nhds h] with y hy
    rw [Real.sign_of_pos h, Real.sign_of_pos hy]

lemma W₀_deriv (r : ℝ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (W₀ q r) (D₀ q r x - x * slope q r x) x := by
  have h := (q.deriv _).comp x ((hasDerivAt_id' x).const_mul r)
  refine ((hasDerivAt_id' x).mul ((sign_deriv hx).sub h)).congr_deriv ?_
  simp only [slope, D₀, Pi.sub_apply, Function.comp_apply]
  ring

def wave (q : EndCut) (r y : ℝ) := ∑' l : ℤ, W₀ q r (y + 2 * l)

include hr in
lemma wave_cont : ContinuousOn (wave q r) (Set.Icc 0 2) := by
  obtain ⟨_,hb,he⟩ := (W₀_decay q hr).local_bound 2
  refine continuousOn_tsum (fun l => ((W₀_cont q hr).comp
    (continuous_id'.add_const (2 * (l : ℝ)))).continuousOn) hb ?_
  intro l x hx
  rw [norm_eq_abs]
  exact he l x (by rw [abs_of_nonneg hx.1]; exact hx.2)

include hr hr' in
lemma wave_diff {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 2) :
    HasDerivAt (wave q r) (1 - y) y := by
  obtain ⟨B,hB,h⟩ := (D₀_decay q hr).local_bound 2
  obtain ⟨C,hC,k⟩ := (weighted_slope_decay q hr).local_bound 2
  let f := fun (l : ℤ) (x : ℝ) => W₀ q r (x + 2 * l)
  let d := fun (l : ℤ) (x : ℝ) => D₀ q r (x + 2 * l) - (x + 2 * l) * slope q r (x + 2 * l)
  have hd (l : ℤ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) : HasDerivAt (f l) (d l x) x := by
    have h0 : x + 2 * l ≠ 0 := by
      rcases le_or_gt 0 l with hl|hl
      · have : (0 : ℝ) ≤ l := by exact_mod_cast hl
        linarith [hx.1]
      · have : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
        linarith [hx.2]
    exact ((W₀_deriv q r h0).comp x ((hasDerivAt_id' x).add_const (2 * (l : ℝ)))).congr_deriv
      (by rw [mul_one])
  have he (l : ℤ) (x : ℝ) (hx : x ∈ Set.Ioo (0 : ℝ) 2) : ‖d l x‖ ≤ B l + C l := by
    have hx' : |x| ≤ 2 := by rw [abs_of_pos hx.1]; exact hx.2.le
    rw [norm_eq_abs]
    exact (abs_sub _ _).trans (add_le_add (h l x hx') (k l x hx'))
  refine (hasDerivAt_tsum_of_isPreconnected (hB.add hC) isOpen_Ioo isPreconnected_Ioo hd he
    hy ((W₀_decay q hr).shift y) hy).congr_deriv ?_
  exact ((saw_open q hr hr' hy).sub (weighted_slope_sum q hr hr' y)).tsum_eq.trans (sub_zero _)

include hr in
lemma wave_mean : (∫ x in (0 : ℝ)..1, wave q r (2*x)) = 0 := by
  let f := fun x => W₀ q r (2*x)
  have hi : Integrable f := ((W₀_decay q hr).int (W₀_cont q hr)).comp_mul_left'
    (by norm_num : (2 : ℝ) ≠ 0)
  have hz : (∫ x, f x) = 0 := by
    have h : (∫ x, weighted q x) = 0 := q.moment
    unfold f
    rw [Measure.integral_comp_mul_left, funext (W₀_scale q hr), integral_const_mul,
      Measure.integral_comp_mul_left, h, smul_zero, mul_zero, smul_zero]
  have hs := hi.hasSum_intervalIntegral_comp_add_int
  rw [hz] at hs
  obtain ⟨B,hB,h⟩ := (W₀_decay q hr).local_bound 2
  refine HasSum.unique ?_ hs
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := fun l : ℤ => fun x : ℝ => f (x + l)) (fun l _ => B l) ?_ ?_ ?_ ?_ ?_
  · intro l
    exact ((W₀_cont q hr).comp (continuous_const.mul
      (continuous_id'.add_const (l : ℝ)))).aestronglyMeasurable
  · intro l
    filter_upwards with x hx
    rw [Set.uIoc_of_le zero_le_one] at hx
    unfold f
    rw [norm_eq_abs, mul_add]
    exact h l _ (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2])
  · exact Eventually.of_forall fun _ _ => hB
  · exact intervalIntegrable_const
  · filter_upwards with x _
    simp only [f, mul_add]
    exact ((W₀_decay q hr).shift (2*x)).hasSum

include hr hr' in
lemma wave_shape : ∃ c : ℝ, ∀ y ∈ Set.Icc (0 : ℝ) 2, wave q r y = c - (y-1)^2 / 2 := by
  let P := fun x : ℝ => -((x-1)^2 / 2)
  have hP (x : ℝ) : HasDerivAt P (1-x) x := by
    refine (((((hasDerivAt_id' x).sub_const 1).pow 2).div_const 2).neg).congr_deriv ?_
    norm_num
  obtain ⟨c,hc⟩ := isOpen_Ioo.exists_eq_add_of_deriv_eq (s := Set.Ioo (0 : ℝ) 2)
    isPreconnected_Ioo (fun x hx => (wave_diff q hr hr' hx).differentiableAt.differentiableWithinAt)
    (fun x _ => (hP x).differentiableAt.differentiableWithinAt)
    (fun x hx => (wave_diff q hr hr' hx).deriv.trans (hP x).deriv.symm)
  have hQ : Continuous (fun x => P x + c) := by unfold P; fun_prop
  have he := hc.of_subset_closure (wave_cont q hr) hQ.continuousOn Set.Ioo_subset_Icc_self
    (by rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 2)])
  exact ⟨c, fun y hy => (he hy).trans (by unfold P; ring)⟩

include hr hr' in
lemma wave_period {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 2) :
    wave q r y = 1 / 6 - (y-1)^2 / 2 := by
  obtain ⟨c,hc⟩ := wave_shape q hr hr'
  have he : (∫ x in (0 : ℝ)..1, wave q r (2*x)) = ∫ x in (0 : ℝ)..1, c - (2*x-1)^2 / 2 := by
    refine intervalIntegral.integral_congr fun x hx => hc _ ?_
    rw [Set.uIcc_of_le zero_le_one] at hx
    constructor <;> linarith [hx.1, hx.2]
  let F := fun x : ℝ => c * x - (2*x-1)^3 / 12
  have hd (x : ℝ) : HasDerivAt F (c - (2*x-1)^2 / 2) x := by
    unfold F
    convert (((hasDerivAt_id' x).const_mul c).sub
      (((((hasDerivAt_id' x).const_mul 2).sub_const 1).pow 3).div_const 12)) using 1
    norm_num ; ring
  rw [wave_mean q hr, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at he
  unfold F at he
  rw [hc y hy]
  linarith

include hr hr' in
theorem weighted_sum (p : Fin 2) (y : ℝ) :
    HasSum (fun l : ℤ => W₀ q r (J p l + y)) (1 / 6 - sd p y ^ 2 / 2) := by
  let a := (p.val : ℝ) + y
  let m := ⌊a / 2⌋
  let z := a - 2 * m
  have hz : z ∈ Set.Icc (0 : ℝ) 2 := by
    unfold z m
    constructor <;> linarith [Int.floor_le (a/2), Int.lt_floor_add_one (a/2)]
  have hs : sd p y = |z - 1| := by
    unfold z m a
    fin_cases p
    · simp only [sd, Fin.zero_eta, ite_true, Nat.cast_zero, zero_add]
      congr 1; ring
    · simp only [sd, Fin.mk_one, one_ne_zero, ite_false, Nat.cast_one, round_eq]
      rw [show (1+y)/2 = y/2+1/2 by ring]
      congr 1; ring
  rw [hs, sq_abs, ← wave_period q hr hr' hz]
  have h := ((W₀_decay q hr).shift z).hasSum
  refine ((Equiv.addRight m).hasSum_iff.mpr h).congr_fun fun l => ?_
  change _ = W₀ q r (z + 2 * (↑(l + m) : ℝ))
  unfold J z a
  push_cast; ring_nf

end
end Halfspace.Noise.Round
