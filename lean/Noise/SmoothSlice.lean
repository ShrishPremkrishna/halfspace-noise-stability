import Noise.SmoothSpec

/-! A uniform L¹ estimate in the unflipped variable. -/

namespace Halfspace.Noise.Smoothing
open Real Filter MeasureTheory Topology
noncomputable section

def D (x : ℝ) := Real.sign x - g x

theorem D_int : Integrable D := by
  obtain ⟨C, _, h⟩ := tail 2
  refine (integrable_inv_one_add_sq.const_mul C).mono'
    (sign_meas.sub g_cont.measurable).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  simpa only [D, sq_abs] using h x

def M := 1 + 2 * ∫ x, |k x|

theorem M_ge : 1 ≤ M := by
  have h : 0 ≤ ∫ x, |k x| := integral_nonneg fun _ => abs_nonneg _
  unfold M
  linarith

theorem M_pos : 0 < M := zero_lt_one.trans_le M_ge

theorem g_bound (x : ℝ) : |g x| ≤ M := by
  have e : g x = 1 - 2 * ∫ t in Set.Ioi x, k t := by linarith [g_tail_eq x]
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs.trans
    (setIntegral_le_integral k_int.abs (Eventually.of_forall fun _ => abs_nonneg _))) (by norm_num))

theorem pair_bound (b u v : ℝ) : |pair b u v| ≤ M ^ 2 := by
  rw [pair, abs_mul, sq]
  exact mul_le_mul (g_bound _) (g_bound _) (abs_nonneg _) M_pos.le

theorem pair_swap (b u v : ℝ) : pair b v u = -pair b u v := by
  rw [pair, pair, add_comm v u, ← neg_sub u v, neg_div, odd, mul_neg]

theorem pair_even (b u v : ℝ) : pair b (-u) v = pair b u v := by
  rw [pair, pair, show -u + v = -(u - v) by ring, show -u - v = -(u + v) by ring,
    neg_div, neg_div, odd, odd, neg_mul_neg, mul_comm]

theorem slice_cont (b v : ℝ) : Continuous (slice b v) := by
  have := g_cont
  unfold slice pair
  fun_prop

theorem slice_even (b v u : ℝ) : slice b v (-u) = slice b v u := by
  rw [slice, slice, pair_even]

theorem shift_int {f : ℝ → ℝ} (hf : Integrable f) {b : ℝ} (hb : 0 < b) (v : ℝ) :
    Integrable (fun x => f ((x + v) / b)) :=
  (hf.comp_div hb.ne').comp_add_right v

theorem shift_eq (f : ℝ → ℝ) {b : ℝ} (hb : 0 < b) (v : ℝ) :
    (∫ x : ℝ, f ((x + v) / b)) = b * ∫ x, f x := by
  rw [integral_add_right_eq_self (fun x => f (x / b)), Measure.integral_comp_div,
    abs_of_pos hb, smul_eq_mul]

def enclosure (b v u : ℝ) :=
  M * |D ((u + v) / b)| + |D ((u + -v) / b)| +
    (Set.Icc (-|v|) |v|).indicator (fun _ => (2 : ℝ)) u

theorem enclose {b : ℝ} (hb : 0 < b) (v u : ℝ) :
    |slice b v u| ≤ enclosure b v u := by
  let x := (u + v) / b
  let y := (u - v) / b
  have h : |Real.sign x * Real.sign y - 1| ≤
      (Set.Icc (-|v|) |v|).indicator (fun _ => (2 : ℝ)) u := by
    by_cases hu : u ∈ Set.Icc (-|v|) |v|
    · rw [Set.indicator_of_mem hu]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_one]
      linarith [mul_le_mul (sign_bound x) (sign_bound y) (abs_nonneg _) zero_le_one]
    rw [Set.indicator_of_notMem hu]
    simp only [Set.mem_Icc, not_and_or, not_le] at hu
    rcases hu with hu | hu
    · rw [Real.sign_of_neg (show x < 0 from div_neg_of_neg_of_pos (by linarith [le_abs_self v]) hb),
        Real.sign_of_neg (show y < 0 from div_neg_of_neg_of_pos (by linarith [neg_le_abs v]) hb)]
      norm_num
    · rw [Real.sign_of_pos (show 0 < x from div_pos (by linarith [neg_le_abs v]) hb),
        Real.sign_of_pos (show 0 < y from div_pos (by linarith [le_abs_self v]) hb)]
      norm_num
  have e : slice b v u = -(g y * D x + Real.sign x * D y) + (Real.sign x * Real.sign y - 1) := by
    change g x * g y - 1 = _
    unfold D
    ring
  rw [e, enclosure, ← sub_eq_add_neg]
  refine (abs_add_le _ _).trans (add_le_add ?_ h)
  rw [abs_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right (g_bound _) (abs_nonneg _))
    (mul_le_of_le_one_left (abs_nonneg _) (sign_bound _))

theorem enclosure_int {b : ℝ} (hb : 0 < b) (v : ℝ) :
    Integrable (enclosure b v) ∧ (∫ u, enclosure b v u) =
      (M + 1) * (∫ x, |D x|) * b + 4 * |v| := by
  have h₁ := (shift_int D_int.abs hb v).const_mul M
  have h₂ := shift_int D_int.abs hb (-v)
  have h₃ : Integrable ((Set.Icc (-|v|) |v|).indicator (fun _ => (2 : ℝ))) :=
    (integrableOn_const (by simp)).integrable_indicator measurableSet_Icc
  refine ⟨(h₁.add h₂).add h₃, ?_⟩
  unfold enclosure
  have h₁₂ := h₁.add h₂
  rw [Pi.add_def] at h₁₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂, integral_const_mul,
    shift_eq (fun x => |D x|) hb, shift_eq (fun x => |D x|) hb,
    integral_indicator measurableSet_Icc, setIntegral_const,
    Real.volume_real_Icc_of_le (neg_le_self (abs_nonneg _)), smul_eq_mul]
  ring

theorem slice_int {b : ℝ} (hb : 0 < b) (v : ℝ) : Integrable (slice b v) :=
  (enclosure_int hb v).1.mono' (slice_cont b v).aestronglyMeasurable
    (Eventually.of_forall fun u => enclose hb v u)

theorem slice_loss : ∃ C : ℝ, 0 < C ∧ ∀ b : ℝ, 0 < b → ∀ v : ℝ,
    Integrable (slice b v) ∧ (∫ u : ℝ, |slice b v u|) ≤ C * (b + |v|) := by
  let C := (M + 1) * (∫ x, |D x|)
  refine ⟨max C 4, lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun b hb v =>
    ⟨slice_int hb v, ?_⟩⟩
  obtain ⟨hi, he⟩ := enclosure_int hb v
  refine (integral_mono (slice_int hb v).abs hi (enclose hb v)).trans ?_
  rw [he, mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hb.le)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))

end
end Halfspace.Noise.Smoothing
