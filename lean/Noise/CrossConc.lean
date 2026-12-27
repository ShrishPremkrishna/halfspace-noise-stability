import Noise.EndSpec
import Noise.EndSplit

/-! Moments of the rounding residual: each power of S/b and each unit form costs a constant. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology
noncomputable section

variable {n : ℕ → ℕ}

theorem res_eq (s : EndSeq n) (q : EndCut) (m : ℕ) (x : Cube (n m)) :
    s.res q m x = Real.sign (s.S m x / s.b m) - q.g (s.S m x / s.b m) := by
  rw [EndSeq.res, EndSeq.f, EndSeq.smooth, div_eq_inv_mul, sign_smul (inv_pos.mpr (s.b_pos m))]

theorem res_tail (q : EndCut) (k : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ,
    |Real.sign x - q.g x| * |x| ^ k ≤ C * (1 / (1 + |x| ^ 2)) := by
  obtain ⟨A, hA, h⟩ := q.tail k
  obtain ⟨B, hB, h'⟩ := q.tail (k + 2)
  refine ⟨A + B, by positivity, fun x => ?_⟩
  rw [mul_one_div, le_div_iff₀ (by positivity)]
  have := abs_nonneg (Real.sign x - q.g x)
  calc _ = |Real.sign x - q.g x| * |x| ^ k + |Real.sign x - q.g x| * |x| ^ (k + 2) := by ring
    _ ≤ |Real.sign x - q.g x| * (1 + |x| ^ k) + |Real.sign x - q.g x| * (1 + |x| ^ (k + 2)) := by
      gcongr <;> linarith
    _ ≤ _ := add_le_add (h x) (h' x)

/-- The usable moments of the residual, at one index with half the mass on small entries. -/
def Mom (q : EndCut) (k : ℕ) (C : ℝ) : Prop :=
  ∀ {n : ℕ → ℕ} (s : EndSeq n) (m : ℕ), 1 / 2 ≤ endMass (s.a m) (2 * s.b m) →
    Ex (fun x => |s.res q m x| * |s.S m x / s.b m| ^ k) ≤ C * s.b m ∧
    ∀ w, Ex (fun x => |s.res q m x| * |s.S m x / s.b m| ^ k * |lin w x|) ≤
      C * s.b m * √(dot w w)

theorem res_moment (est : EndEstimates) (q : EndCut) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ Mom q k C := by
  obtain ⟨A, hA, h⟩ := res_tail q k
  obtain ⟨B, hB, h'⟩ := est.tilted 1
  refine ⟨A * B, by positivity, fun s m hm => ?_⟩
  have key (v) (hv : dot v v ≤ 1) :
      Ex (fun x => |s.res q m x| * |s.S m x / s.b m| ^ k * exp |lin v x|) ≤ A * B * s.b m := by
    have := h' (s.a m) v (s.b m) 0 (s.b_pos m) hm hv
    calc _ ≤ Ex (fun x => A * (exp |lin v x| / (1 + |(lin (s.a m) x - 0) / s.b m| ^ 2))) :=
          Ex_mono fun x => by
            rw [res_eq, sub_zero]
            calc _ ≤ A * (1 / (1 + |s.S m x / s.b m| ^ 2)) * exp |lin v x| :=
                  mul_le_mul_of_nonneg_right (h _) (exp_pos _).le
              _ = _ := by rw [EndSeq.S]; ring
      _ ≤ _ := by rw [Ex_mul_left, mul_assoc]; gcongr
  constructor
  · refine le_trans (Ex_mono fun x => ?_) (key 0 (by simp))
    simp
  · intro w
    rcases (dot_self_nonneg w).eq_or_lt with h0 | h0
    · rw [(dot_self_eq_zero w).mp h0.symm]; simp
    · have hs := sqrt_pos.mpr h0
      have h1 := key ((√(dot w w))⁻¹ • w) (by
        rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv, mul_self_sqrt h0.le,
          inv_mul_cancel₀ h0.ne'])
      calc _ ≤ Ex (fun x => √(dot w w) * (|s.res q m x| * |s.S m x / s.b m| ^ k *
              exp |lin ((√(dot w w))⁻¹ • w) x|)) := Ex_mono fun x => by
            have e : |lin w x| = √(dot w w) * |lin ((√(dot w w))⁻¹ • w) x| := by
              rw [lin_smul, abs_mul, abs_of_pos (inv_pos.mpr hs), mul_inv_cancel_left₀ hs.ne']
            have k1 : |lin ((√(dot w w))⁻¹ • w) x| ≤ exp |lin ((√(dot w w))⁻¹ • w) x| := by
              linarith [add_one_le_exp |lin ((√(dot w w))⁻¹ • w) x|]
            rw [e, mul_left_comm]
            gcongr
        _ ≤ _ := by rw [Ex_mul_left]; nlinarith

theorem mass_eventually (est : EndEstimates) (s : EndSeq n) :
    ∀ᶠ m in atTop, 1 / 2 ≤ endMass (s.a m) (2 * s.b m) := by
  filter_upwards [s.ell_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num))] with m hm
  linarith [(est.split s).small_mass m]

theorem d_eventually (s : EndSeq n) : ∀ᶠ m in atTop, s.d m ^ 2 ≤ 1 / 8 := by
  have h := (s.d_zero.pow 2).eventually (gt_mem_nhds (show (0 : ℝ) ^ 2 < 1 / 8 by norm_num))
  exact h.mono fun _ h => h.le

theorem b_eq (s : EndSeq n) (m : ℕ) : s.b m = s.d m * √(s.ell m) := rfl

/-- The three error sizes that occur are small against the scale. -/
theorem scale_small (s : EndSeq n) {u v : ℕ → ℝ} (C : ℝ)
    (h : ∀ᶠ m in atTop, |u m - v m| ≤ C * (s.scale m * (√(s.ell m) + s.d m + s.ell m))) :
    s.Approx u v := by
  have l : Tendsto (fun m => C * (√(s.ell m) + s.d m + s.ell m)) atTop (𝓝 0) := by
    have := ((s.ell_zero.sqrt.add s.d_zero).add s.ell_zero).const_mul C
    simpa using this
  refine squeeze_zero_norm' (h.mono fun m hm => ?_) l
  rw [norm_div, norm_eq_abs, norm_of_nonneg (s.scale_pos m).le, div_le_iff₀ (s.scale_pos m)]
  linarith

end
end Halfspace.Noise.Cross
