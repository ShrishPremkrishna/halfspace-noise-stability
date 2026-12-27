import Noise.RoundPoisson

/-! The first sawtooth identity. Removing the jumps before summation also gives the
continuous test needed for the projection along a small rounding error. -/

namespace Halfspace.Noise.Round
open Real Filter Topology
noncomputable section
variable (q : EndCut) {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2)

def D₀ (q : EndCut) (r x : ℝ) := Real.sign x - q.g (r * x)

include hr in
lemma D₀_decay : Decay (D₀ q r) := by
  have h := (decay_res q).scale hr
  simp only [residual, sign_smul hr] at h
  exact h

lemma D₀_neg (r x : ℝ) : D₀ q r (-x) = -D₀ q r x := by
  rw [D₀, D₀, Real.sign_neg, mul_neg, q.odd]; ring

include hr in
lemma midpoint (p : Fin 2) (u : ℤ) :
    HasSum (fun l : ℤ => D₀ q r (J p l + (u : ℝ))) 0 := by
  let f := fun l : ℤ => D₀ q r (J p l + (u : ℝ))
  have hs : Summable f := ((D₀_decay q hr).shift (p.val + (u : ℝ))).congr fun l => by
    unfold f J; push_cast; ring_nf
  let e : ℤ ≃ ℤ := (Equiv.neg ℤ).trans (Equiv.subRight ((p.val : ℤ) + u))
  have h : ∀ l, f (e l) = -f l := by
    intro l
    unfold f
    rw [← D₀_neg]
    change D₀ q r (↑(J p (-l - (p.val + u))) + (u : ℝ)) = _
    unfold J; push_cast; ring_nf
  have he := e.tsum_eq f
  simp only [h, tsum_neg] at he
  have hz : ∑' l, f l = 0 := by linarith
  exact hz ▸ hs.hasSum

def base (q : EndCut) (r : ℝ) (l : ℤ) (y : ℝ) :=
  Real.sign (2 * (l : ℝ)) - q.g (r * (y + 2 * l))

lemma base_deriv (r : ℝ) (l : ℤ) (y : ℝ) :
    HasDerivAt (base q r l) (-slope q r (y + 2*l)) y := by
  have h := (q.deriv _).comp y (((hasDerivAt_id' y).add_const (2 * (l : ℝ))).const_mul r)
  exact (h.const_sub _).congr_deriv (by simp only [slope]; ring)

include hr in
lemma base_zero : HasSum (fun l => base q r l 0) 0 := by
  simpa only [base, D₀, J, Fin.val_zero, Nat.cast_zero, Int.cast_add, Int.cast_mul,
    Int.cast_zero, Int.cast_ofNat, add_zero, zero_add] using midpoint q hr 0 0

include hr hr' in
lemma base_diff (y : ℝ) :
    (Summable fun l => base q r l y) ∧ HasDerivAt (fun x => ∑' l, base q r l x) (-1) y := by
  let R := |y| + 1
  obtain ⟨B,hB,h⟩ := (slope_decay q hr).local_bound R
  let I := Set.Ioo (-R) R
  have h0 : 0 ∈ I := by unfold I R; constructor <;> linarith [abs_nonneg y]
  have hy : y ∈ I := abs_lt.mp (by unfold R; linarith)
  have hder (l : ℤ) (x : ℝ) (_ : x ∈ I) := base_deriv q r l x
  have hle (l : ℤ) (x : ℝ) (hx : x ∈ I) : ‖-slope q r (x + 2*l)‖ ≤ B l := by
    rw [norm_neg, Real.norm_eq_abs]
    exact h l x (abs_lt.mpr hx).le
  have hp := (base_zero q hr).summable
  refine ⟨summable_of_summable_hasDerivAt_of_isPreconnected hB isOpen_Ioo isPreconnected_Ioo
    hder hle h0 hp hy, ?_⟩
  exact (hasDerivAt_tsum_of_isPreconnected hB isOpen_Ioo isPreconnected_Ioo hder hle h0 hp hy).congr_deriv
    ((slope_sum q hr hr' y).neg.tsum_eq)

include hr hr' in
lemma base_sum (y : ℝ) : HasSum (fun l => base q r l y) (-y) := by
  let f := fun x => (∑' l, base q r l x) + x
  have h (x : ℝ) : HasDerivAt f 0 x :=
    ((base_diff q hr hr' x).2.add (hasDerivAt_id' x)).congr_deriv (by norm_num)
  have h0 := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) y 0
  unfold f at h0
  rw [(base_zero q hr).tsum_eq] at h0
  exact ((base_diff q hr hr' y).1.hasSum_iff).mpr (by linarith)

include hr hr' in
lemma saw_open {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) 2) :
    HasSum (fun l : ℤ => D₀ q r (y + 2 * l)) (1-y) := by
  rw [sub_eq_add_neg]
  refine ((hasSum_ite_eq (0 : ℤ) (1 : ℝ)).add (base_sum q hr hr' y)).congr_fun fun l => ?_
  unfold base D₀
  rcases lt_trichotomy l 0 with h|rfl|h
  · have h1 : (l : ℝ) ≤ -1 := by exact_mod_cast (show l ≤ -1 by omega)
    rw [ite_eq_right h.ne, Real.sign_of_neg (by linarith : 2 * (l : ℝ) < 0),
      Real.sign_of_neg (by linarith [hy.2] : y + 2 * (l : ℝ) < 0), zero_add]
  · simp only [ite_true, Int.cast_zero, mul_zero, add_zero, Real.sign_zero, Real.sign_of_pos hy.1]
    ring
  · have h1 : 0 < (l : ℝ) := by exact_mod_cast h
    rw [ite_eq_right h.ne', Real.sign_of_pos (by linarith : 0 < 2 * (l : ℝ)),
      Real.sign_of_pos (by linarith [hy.1] : 0 < y + 2 * (l : ℝ)), zero_add]

end
end Halfspace.Noise.Round
