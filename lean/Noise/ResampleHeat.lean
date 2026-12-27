import Noise.GaussSpec

/-! The scalar heat equation for a translated Gaussian sign, including all
spatial derivatives. The variance parameter stays positive at both endpoints. -/
namespace Halfspace.Noise
open Real
open scoped ContDiff
noncomputable section

private theorem q_smooth : ContDiff ℝ ∞ Q1 := by
  refine contDiff_infty_iff_deriv.mpr ⟨fun x => (Q1_deriv x).differentiableAt, ?_⟩
  rw [show deriv Q1 = fun x => k0 * exp (-x^2/2) from funext fun x => (Q1_deriv x).deriv]
  fun_prop

private theorem q_diff (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j Q1) (iteratedDeriv (j+1) Q1 x) x := by
  rw [iteratedDeriv_succ]
  exact (q_smooth.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j) x).hasDerivAt

private theorem q_rec (j : ℕ) (x : ℝ) :
    iteratedDeriv (j+2) Q1 x =
    -x * iteratedDeriv (j+1) Q1 x - j * iteratedDeriv j Q1 x := by
  induction j generalizing x with
  | zero =>
    have h : iteratedDeriv 1 Q1 = fun y => k0 * exp (-y^2/2) := by
      rw [iteratedDeriv_one]
      exact funext fun y => (Q1_deriv y).deriv
    rw [iteratedDeriv_succ, h, ((gauss_deriv' x).const_mul k0).deriv]
    push_cast
    ring
  | succ j ih =>
    have h := ((hasDerivAt_id' x).neg.mul (q_diff (j+1) x)).sub ((q_diff j x).const_mul (j:ℝ))
    have he : iteratedDeriv (j+2) Q1 =
        fun y => -y * iteratedDeriv (j+1) Q1 y - j * iteratedDeriv j Q1 y := funext ih
    rw [show j.succ+2 = j+2+1 by omega, iteratedDeriv_succ]
    conv_lhs => rw [he]
    refine (h.congr_deriv ?_).deriv
    simp only [Pi.neg_apply, Nat.cast_add, Nat.cast_one]
    ring

theorem H_spatial (v a : ℝ) (j : ℕ) :
    iteratedDeriv j (H v a) = fun x =>
      (v / √(1-v^2))^j * iteratedDeriv j Q1 ((v*x-a) / √(1-v^2)) := by
  induction j with
  | zero => funext x; simp [H]
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    have h := (((hasDerivAt_id' x).const_mul v).sub_const a).div_const (√(1-v^2))
    have he := ((q_diff j _).comp x h).const_mul ((v / √(1-v^2))^j)
    exact (he.congr_deriv (by ring)).deriv

def heatDen (t s : ℝ) := √(1-t^2 + t^2*(1-t^2)*(1-s^2))

def heat (j : ℕ) (t b s z : ℝ) :=
  (t / heatDen t s)^j * iteratedDeriv j Q1 ((b+t*z) / heatDen t s)

theorem heat_spatial (j : ℕ) (t b s z : ℝ) :
    HasDerivAt (heat j t b s) (heat (j+1) t b s z) z := by
  have h := (((hasDerivAt_id' z).const_mul t).const_add b).div_const (heatDen t s)
  have he := ((q_diff j _).comp z h).const_mul ((t / heatDen t s)^j)
  exact he.congr_deriv (by dsimp [heat]; ring)

theorem heat_jet (j : ℕ) (t b s : ℝ) :
    iteratedDeriv j (heat 0 t b s) = heat j t b s := by
  induction j with
  | zero => exact iteratedDeriv_zero
  | succ j ih =>
    rw [iteratedDeriv_succ, ih]
    exact funext fun z => (heat_spatial j t b s z).deriv

theorem heatDen_lower {t s : ℝ} (ht : t^2 < 1) (hs : |s| ≤ 1) :
    0 < √(1-t^2) ∧ √(1-t^2) ≤ heatDen t s := by
  refine ⟨sqrt_pos.mpr (sub_pos.mpr ht), sqrt_le_sqrt (le_add_of_nonneg_right ?_)⟩
  have he := pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs, one_pow] at he
  exact mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ht.le)) (sub_nonneg.mpr he)

private theorem heatDen_diff {t s : ℝ} (hd : 0 < heatDen t s) :
    HasDerivAt (heatDen t) (-s * (1-t^2) * t^2 / heatDen t s) s := by
  have h := ((((hasDerivAt_id' s).pow 2).const_sub 1).const_mul (t^2*(1-t^2))).const_add (1-t^2)
  refine (h.sqrt (ne_of_gt (sqrt_pos.mp hd))).congr_deriv ?_
  dsimp [heatDen]
  ring

private theorem scale_diff (j : ℕ) {d : ℝ} (hd : 0 < d) (t a : ℝ) :
    HasDerivAt (fun r => (t/r)^j * iteratedDeriv j Q1 (a/r))
      ((t/d)^j * iteratedDeriv (j+2) Q1 (a/d) / d) d := by
  have h (c : ℝ) : HasDerivAt (fun r => c/r) (-(c/d)/d) d := by
    refine ((hasDerivAt_const d c).div (hasDerivAt_id' d) hd.ne').congr_deriv ?_
    ring
  have he : HasDerivAt (fun r => (t/r)^j) (-(j:ℝ) * (t/d)^j / d) d := by
    refine ((h t).pow j).congr_deriv ?_
    cases j with
    | zero => simp
    | succ j =>
      simp only [Nat.succ_sub_one, pow_succ]
      ring
  refine (he.mul ((q_diff j _).comp d (h a))).congr_deriv ?_
  rw [q_rec]
  dsimp
  ring

theorem heat_time (j : ℕ) (t b s z : ℝ) (hd : 0 < heatDen t s) :
    HasDerivAt (fun r => heat j t b r z) (-s * (1-t^2) * heat (j+2) t b s z) s := by
  refine ((scale_diff j hd t (b + t*z)).comp s (heatDen_diff hd)).congr_deriv ?_
  simp only [heat, pow_add, div_pow]
  ring

theorem heat_path (j : ℕ) (t b s w : ℝ) (hd : 0 < heatDen t s) :
    HasDerivAt (fun r => heat j t b r (r*w))
      (w * heat (j+1) t b s (s*w) - s * (1-t^2) * heat (j+2) t b s (s*w)) s := by
  have hd' := heatDen_diff hd
  have ha := ((hasDerivAt_const s t).div hd' hd.ne').pow j
  have hc := (hasDerivAt_const s (b+t*(s*w))).div hd' hd.ne'
  have hv := ((((hasDerivAt_id' s).mul_const w).const_mul t).const_add b).div hd' hd.ne'
  have he := (heat_time j t b s (s*w) hd).unique (ha.mul ((q_diff j _).comp s hc))
  refine (ha.mul ((q_diff j _).comp s hv)).congr_deriv ?_
  conv_rhs => rw [sub_eq_add_neg, ← neg_mul, ← neg_mul, he]
  simp only [heat, Pi.pow_apply, Pi.div_apply, Function.comp_apply, pow_succ]
  field_simp
  ring

end
end Halfspace.Noise
