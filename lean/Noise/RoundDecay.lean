import Noise.RoundSum
import Noise.EndSpec

/-! Decay estimates used in the periodization formulas and in the nonresonant comparison. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology MeasureTheory Asymptotics
noncomputable section

def Decay (f : ℝ → ℝ) : Prop := ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| * (1 + x ^ 2) ≤ C

variable {f : ℝ → ℝ}

lemma decay_weighted (h : ∀ j : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, |f x| * (1 + |x| ^ j) ≤ C) :
    Decay (fun x => x * f x) := by
  obtain ⟨A,hA,ha⟩ := h 1
  obtain ⟨B,hB,hb⟩ := h 3
  refine ⟨A + B, by positivity, fun x => ?_⟩
  rw [abs_mul, ← sq_abs x]
  linarith [ha x, hb x, abs_nonneg (f x)]

lemma decay_k (q : EndCut) : Decay q.k := by
  simpa only [Decay, sq_abs] using q.k_tail 2

def residual (q : EndCut) (x : ℝ) := Real.sign x - q.g x
def weighted (q : EndCut) (x : ℝ) := x * residual q x

lemma decay_res (q : EndCut) : Decay (residual q) := by
  simpa only [Decay, residual, sq_abs] using q.tail 2

lemma decay_w (q : EndCut) : Decay (weighted q) := decay_weighted q.tail

lemma g_cont (q : EndCut) : Continuous q.g :=
  continuous_iff_continuousAt.mpr fun x => (q.deriv x).continuousAt

lemma weighted_eq (q : EndCut) (x : ℝ) : weighted q x = |x| - x * q.g x := by
  rw [weighted, residual, mul_sub]
  rcases lt_trichotomy x 0 with h|rfl|h
  · rw [Real.sign_of_neg h, abs_of_neg h]; ring
  · simp
  · rw [Real.sign_of_pos h, abs_of_pos h, mul_one]

lemma weighted_cont (q : EndCut) : Continuous (weighted q) := by
  simp only [show weighted q = fun x => |x| - x * q.g x from funext (weighted_eq q)]
  have := g_cont q
  fun_prop

lemma Decay.int (h : Decay f) (hc : Continuous f) : Integrable f := by
  obtain ⟨C,_,h⟩ := h
  refine (integrable_inv_one_add_sq.const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h x

lemma Decay.scale (h : Decay f) {a : ℝ} (ha : 0 < a) : Decay (fun x => f (a*x)) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C + C / a ^ 2, by positivity, fun x => ?_⟩
  have hh := h (a*x)
  rw [mul_pow] at hh
  rw [mul_add, mul_one]
  have h0 : 0 ≤ |f (a*x)| * (a^2 * x^2) := by positivity
  refine add_le_add (by linarith) ?_
  rw [le_div_iff₀ (by positivity)]
  linarith [abs_nonneg (f (a*x))]

lemma Decay.mul (h : Decay f) (a : ℝ) : Decay fun x => a * f x := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨|a| * C + 1, by positivity, fun x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h x) (abs_nonneg _)).trans
    (le_add_of_nonneg_right zero_le_one)

lemma Decay.big (h : Decay f) :
    (fun x => (f x : ℂ)) =O[cocompact ℝ] fun x => |x| ^ (-(2 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := h
  refine IsBigO.of_bound C ?_
  filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with x hx
  have h0 : x ≠ 0 := hx
  rw [Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg (abs_nonneg _),
    abs_of_nonneg (inv_nonneg.mpr (rpow_nonneg (abs_nonneg x) 2)), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  norm_cast
  rw [sq_abs]
  linarith [h x, abs_nonneg (f x)]

lemma Decay.local_bound (h : Decay f) (R : ℝ) :
    ∃ B : ℤ → ℝ, Summable B ∧ ∀ l : ℤ, ∀ x : ℝ, |x| ≤ R → |f (x + 2 * l)| ≤ B l := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨_, weight_summable.mul_left (C * (2 + R ^ 2)), fun l x hx => ?_⟩
  rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
  have hx' := sq_le_sq' (abs_le.mp hx).1 (abs_le.mp hx).2
  have he : 1 + (l : ℝ) ^ 2 ≤ (1 + (x + 2 * (l : ℝ)) ^ 2) * (2 + R ^ 2) := by
    nlinarith [sq_nonneg (x + l), sq_nonneg ((x + 2 * l) * R)]
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h _) (by positivity))

lemma Decay.shift (h : Decay f) (x : ℝ) : Summable fun l : ℤ => f (x + 2 * l) := by
  obtain ⟨_, hb, he⟩ := h.local_bound |x|
  exact hb.of_norm_bounded fun l => by rw [Real.norm_eq_abs]; exact he l _ le_rfl

end
end Halfspace.Noise.Round
