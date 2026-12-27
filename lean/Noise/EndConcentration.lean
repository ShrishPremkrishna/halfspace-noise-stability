import Noise.EndTests

/-! Section 6.1, plus the large-scale and deleted-coordinate versions. -/
namespace Halfspace.Noise
open Real Finset Filter Topology
noncomputable section

theorem EndCut.res_weight (q : EndCut) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, |Real.sign x - q.g x| * (1 + |x| ^ j) * (1 + |x| ^ 2) ≤ C := by
  obtain ⟨A, hA, ha⟩ := q.tail j
  obtain ⟨B, hB, hb⟩ := q.tail 2
  obtain ⟨C, hC, hc⟩ := q.tail (j + 2)
  refine ⟨A+B+C, by positivity, fun x => ?_⟩
  have h := hc x
  rw [pow_add] at h
  linarith only [ha x, hb x, h, abs_nonneg (Real.sign x - q.g x)]

namespace EndSeq
variable {n : ℕ → ℕ} (s : EndSeq n)

theorem end_b_le_d (m : ℕ) : s.b m ≤ s.d m :=
  mul_le_of_le_one_right (s.d_pos m).le (sqrt_le_one.mpr (s.ell_le m))

theorem mass_eventually : ∀ᶠ m in atTop, 1 / 2 ≤ endMass (s.a m) (2 * s.b m) := by
  filter_upwards [s.ell_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with m hm
  linarith [s.small_mass m]

theorem mass_delete_eventually : ∀ᶠ m in atTop, ∀ i : Fin (n m),
    1 / 2 ≤ endMass (Function.update (s.a m) i 0) (2 * s.b m) := by
  filter_upwards [s.ell_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    s.h_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/4)] with m hm hh i
  refine le_trans ?_ (endMass_delete (s.a m) i _)
  have h := abs_le.mp ((s.le m i).trans hh)
  nlinarith [s.small_mass m, h.1, h.2]

/-- Uniform in all forms v with squared norm bounded by M. -/
theorem res_tilted (q : EndCut) (j : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ v : Fin (n m) → ℝ, dot v v ≤ M →
    Ex (fun x => |s.res q m x| * (1 + |s.S m x / s.b m| ^ j) * exp |lin v x|) ≤ C * s.b m := by
  obtain ⟨A, hA, h⟩ := q.res_weight j
  refine ⟨A * (64 * exp (exp M * M / 2) * √(π / 2)), by positivity, ?_⟩
  filter_upwards [s.mass_eventually] with m hm v hv
  have he := end_tilted_test (s.a m) v 0 (s.b_pos m) hm hv hA.le
    (fun t => (Real.sign t - q.g t) * (1 + |t| ^ j)) (by
      intro t
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + |t| ^ j)]
      exact h t)
  have e (t : ℝ) : Real.sign (t / s.b m) = Real.sign t := by
    rw [← inv_mul_eq_div, sign_smul (inv_pos.mpr (s.b_pos m))]
  have e' (t : ℝ) : |1 + |t| ^ j| = 1 + |t| ^ j := abs_of_nonneg (by positivity)
  simp only [sub_zero, abs_mul, e', e] at he
  rw [mul_assoc A]
  exact he

theorem tilted_at_d (M : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ m in atTop, ∀ v : Fin (n m) → ℝ, dot v v ≤ M →
    ∀ F : ℝ → ℝ, (∀ t, |F t| * (1 + |t| ^ 2) ≤ 1) →
    Ex (fun x => |F (s.S m x / s.d m)| * exp |lin v x|) ≤ C * s.d m := by
  refine ⟨64 * exp (exp M * M / 2) * √(π / 2), by positivity, ?_⟩
  filter_upwards [s.mass_eventually] with m hm v hv F hF
  have h := hm.trans (endMass_mono _ (mul_le_mul_of_nonneg_left (s.end_b_le_d m) zero_le_two))
  simpa only [sub_zero, one_mul, S] using end_tilted_test _ _ 0 (s.d_pos m) h hv zero_le_one F hF

theorem sparse_deleted :
    ∀ᶠ m in atTop, ∀ i : Fin (n m), ∀ y : ℝ, ∀ F : ℝ → ℝ,
    (∀ t, |F t| * (1 + |t| ^ 2) ≤ 1) →
    sparseMean (Function.update (s.a m) i 0) (s.d m) (fun x => |F ((x - y) / s.b m)|) ≤
      32 * √(π / 2) * (s.b m / s.d m) := by
  filter_upwards [s.mass_delete_eventually] with m hm i y F hF
  simpa only [one_mul] using end_sparse_test _ y (s.d_pos m) (by linarith [s.r_pos m])
    (s.b_pos m) (hm i) zero_le_one F hF

end EndSeq
end
end Halfspace.Noise
