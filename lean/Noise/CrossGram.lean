import Noise.CrossRep
import Noise.CrossLimit
import Noise.CrossConc

/-! The Gram form of the localized test: E Y² exp(-S²/2d²) is at most d (|u|² + o(1)). -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

theorem band_mass {b t : ℝ} {k : ℕ} (a : Fin k → ℝ) (hm : 1 / 2 ≤ endMass a (2 * b)) (ht : |t| * (2 * b) ≤ 1) :
    exp (-((∑ i, sin (t * a i) ^ 2) / 2)) ≤ exp (-(t ^ 2 / 16)) := by
  rw [exp_le_exp, neg_le_neg_iff]
  linarith [end_sine_mass a hm ht]

theorem lin_exp (t : ℝ) : (1 + t ^ 2) * exp (-(t ^ 2 / 16)) ≤ 32 * exp (-(1 / 32) * t ^ 2) := by
  have h : 1 + t ^ 2 ≤ 32 * exp (t ^ 2 / 32) := by linarith [add_one_le_exp (t ^ 2 / 32), sq_nonneg t]
  calc _ ≤ 32 * exp (t ^ 2 / 32) * exp (-(t ^ 2 / 16)) := by gcongr
    _ = _ := by rw [mul_assoc, ← exp_add]; congr 2; ring

theorem mol_gram (est : EndEstimates) (s : EndSeq n) (q : EndCut) (u : ∀ m, Fin (n m) → ℝ) {M : ℝ}
    (hu : ∀ m, dot (u m) (u m) ≤ M) (ho : Tendsto (fun m => dot (u m) (s.a m)) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun m => Ex (fun x => lin (u m) x ^ 2 * mol q ε (s.S m x / s.d m)) / s.d m -
      dot (u m) (u m)) atTop (𝓝 0) := by
  have hM : 0 ≤ M := (dot_self_nonneg _).trans (hu 0)
  set K := ∫ y, |q.k y| with hK
  have hK0 : 0 ≤ K := integral_nonneg fun _ => abs_nonneg _
  let F (m : ℕ) (t : ℝ) := exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t)) * sqM (s.a m) (u m) t -
    exp (-t ^ 2 / 2) * dot (u m) (u m)
  have hkc := kc_cont q
  have hsq (m : ℕ) : Continuous (sqM (s.a m) (u m)) := by unfold sqM Ex; fun_prop
  have hB1 : Integrable fun t : ℝ => K * exp 1 * M * (32 * exp (-(1 / 32) * t ^ 2)) :=
    ((integrable_exp_neg_mul_sq (by norm_num)).const_mul 32).const_mul _
  have small : ∀ᶠ m in atTop, 2 * s.b m ≤ 100 * (ε * s.d m) := by
    have := s.ell_zero.sqrt.eventually (ge_mem_nhds (show √0 < 50 * ε by simpa using hε))
    filter_upwards [this] with m hm
    rw [b_eq]; nlinarith [s.d_pos m]
  have main : ∀ᶠ m in atTop, ∀ t : ℝ, |exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t)) *
      sqM (s.a m) (u m) t| ≤ K * exp 1 * M * (32 * exp (-(1 / 32) * t ^ 2)) := by
    filter_upwards [small, mass_eventually est s] with m h1 h2 t
    have hd := s.d_pos m
    by_cases hw : 1 / 100 < |ε * (s.d m * t)|
    · rw [kc_support q hw]; simp; positivity
    · have ht : |t| * (2 * s.b m) ≤ 1 := by
        rw [abs_mul, abs_mul, abs_of_pos hε, abs_of_pos hd, not_lt] at hw
        nlinarith [mul_le_mul_of_nonneg_left h1 (abs_nonneg t)]
      have h3 := sqM_bound (s.a m) (u m) (s.unit m) t
      have h4 := band_mass (s.a m) h2 ht
      have h5 : exp (-(s.d m * t) ^ 2 / 2) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [sq_nonneg (s.d m * t)])
      have hdu := dot_self_nonneg (u m)
      rw [abs_mul, abs_mul, abs_of_pos (exp_pos _)]
      calc _ ≤ 1 * K * (exp 1 * M * (1 + t ^ 2) * exp (-(t ^ 2 / 16))) := by
            refine mul_le_mul (mul_le_mul h5 (kc_bound q _) (abs_nonneg _) zero_le_one)
              (h3.trans ?_) (abs_nonneg _) (by positivity)
            gcongr
            exact hu m
        _ = K * exp 1 * M * ((1 + t ^ 2) * exp (-(t ^ 2 / 16))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (lin_exp t) (by positivity)
  have hG := gauss_integrable
  have cont1 (m : ℕ) : Continuous fun t => exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t)) *
      sqM (s.a m) (u m) t := by have := hsq m; fun_prop
  have lim : Tendsto (fun m => ∫ t, F m t) atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => K * exp 1 * M * (32 * exp (-(1 / 32) * t ^ 2)) + exp (-t ^ 2 / 2) * M)
      (.of_forall fun m => ((cont1 m).sub (by fun_prop)).aestronglyMeasurable) ?_
      (hB1.add (hG.mul_const M)) (.of_forall fun t => ?_)
    · filter_upwards [main] with m hm
      refine .of_forall fun t => (abs_sub _ _).trans (add_le_add (hm t) ?_)
      rw [abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (dot_self_nonneg _)]
      gcongr; exact hu m
    · have hdt : Tendsto (fun m => s.d m * t) atTop (𝓝 0) := by simpa using s.d_zero.mul_const t
      have c1 : Tendsto (fun m => exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t))) atTop (𝓝 1) := by
        have hc : Continuous fun y : ℝ => exp (-y ^ 2 / 2) * kc q (ε * y) := by fun_prop
        have := (hc.tendsto 0).comp hdt
        have e : exp (-(0 : ℝ) ^ 2 / 2) * kc q (ε * 0) = 1 := by simp [kc_zero]
        rw [e] at this
        exact this
      have c2 := sqM_tendsto s.a u s.h t s.unit hu s.le s.h_zero ho
      have bd : ∀ m, |sqM (s.a m) (u m) t| ≤ exp 1 * M * (1 + t ^ 2) := fun m => by
        refine (sqM_bound (s.a m) (u m) (s.unit m) t).trans ?_
        have : exp (-((∑ k, sin (t * s.a m k) ^ 2) / 2)) ≤ 1 :=
          exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)))
        have hdu := dot_self_nonneg (u m)
        refine (mul_le_of_le_one_right (by positivity) this).trans ?_
        gcongr; exact hu m
      have c3 : Tendsto (fun m => (exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t)) - 1) *
          sqM (s.a m) (u m) t) atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun m => |exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t)) - 1| *
          (exp 1 * M * (1 + t ^ 2))) (fun m => ?_) ?_
        · rw [norm_eq_abs, abs_mul]; gcongr; exact bd m
        · have := ((c1.sub_const 1).abs).mul_const (exp 1 * M * (1 + t ^ 2))
          simpa using this
      have := c3.add c2
      rw [add_zero] at this
      exact this.congr fun m => by simp only [F]; ring
  rw [integral_zero] at lim
  have h2 := lim.div_const √(2 * π)
  rw [zero_div] at h2
  refine h2.congr' ?_
  filter_upwards [main] with m hm
  have hd := s.d_pos m
  have hp : 0 < √(2 * π) := by positivity
  have i1 : Integrable fun t => exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t)) *
      sqM (s.a m) (u m) t := hB1.mono' (cont1 m).aestronglyMeasurable (.of_forall hm)
  have g : ∫ t : ℝ, exp (-t ^ 2 / 2) = √(2 * π) := by
    have := line_cos 0
    simpa [g0] using this
  have r := gram_rep q (s.a m) (u m) hd ε
  change (∫ t, F m t) / _ = _
  simp only [F]
  rw [integral_sub i1 (hG.mul_const _), integral_mul_const, g]
  change √(2 * π) * Ex (fun x => lin (u m) x ^ 2 * mol q ε (s.S m x / s.d m)) = _ at r
  have r' : (∫ t : ℝ, exp (-(s.d m * t) ^ 2 / 2) * kc q (ε * (s.d m * t)) * sqM (s.a m) (u m) t) =
      √(2 * π) * Ex (fun x => lin (u m) x ^ 2 * mol q ε (s.S m x / s.d m)) / s.d m := by
    rw [r, mul_div_cancel_left₀ _ hd.ne']
  rw [r', sub_div, mul_div_assoc, mul_div_cancel_left₀ _ hp.ne', mul_div_cancel_left₀ _ hp.ne']

theorem gram_upper (est : EndEstimates) (s : EndSeq n) (q : EndCut) (u : ∀ m, Fin (n m) → ℝ) {M : ℝ}
    (hu : ∀ m, dot (u m) (u m) ≤ M) (ho : Tendsto (fun m => dot (u m) (s.a m)) atTop (𝓝 0))
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ m in atTop, Ex (fun x => lin (u m) x ^ 2 * g0 (s.S m x / s.d m)) ≤
      s.d m * (dot (u m) (u m) + η) := by
  obtain ⟨A, hA, h1⟩ := mol_error q
  obtain ⟨B, hB, h2⟩ := est.tilted M
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 2 * A * B * ε ≤ η / 2 := by
    refine ⟨min 1 (η / (4 * A * B)), by positivity, min_le_left _ _, ?_⟩
    calc _ ≤ 2 * A * B * (η / (4 * A * B)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp; norm_num
  have l := (mol_gram est s q u hu ho hε).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [l, mass_eventually est s] with m l1 hm
  have hd := s.d_pos m
  have hbd : s.b m ≤ s.d m := by
    rw [b_eq]; exact mul_le_of_le_one_right hd.le (sqrt_le_one.mpr (s.ell_le m))
  have hm' : 1 / 2 ≤ endMass (s.a m) (2 * s.d m) := by
    refine hm.trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _)
    rw [mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.trans (by linarith)⟩
  have t := h2 (s.a m) (u m) (s.d m) 0 hd hm' (hu m)
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hd] at l1
  have diff : Ex (fun x => lin (u m) x ^ 2 * g0 (s.S m x / s.d m)) ≤
      Ex (fun x => lin (u m) x ^ 2 * mol q ε (s.S m x / s.d m)) + 2 * A * ε * (B * s.d m) := by
    refine le_trans (Ex_mono (G := fun x => lin (u m) x ^ 2 * mol q ε (s.S m x / s.d m) + 2 * A * ε *
      (exp |lin (u m) x| / (1 + |(lin (s.a m) x - 0) / s.d m| ^ 2))) fun x => ?_) ?_
    · have k := (abs_le.mp (h1 ε hε hε1 (s.S m x / s.d m))).2
      have k2 : lin (u m) x ^ 2 ≤ 2 * exp |lin (u m) x| := by
        have := quadratic_le_exp_of_nonneg (abs_nonneg (lin (u m) x))
        rw [sq_abs] at this
        linarith [abs_nonneg (lin (u m) x)]
      rw [sub_zero, sq_abs]
      change _ ≤ _ + 2 * A * ε * (exp |lin (u m) x| / (1 + (s.S m x / s.d m) ^ 2))
      set y := s.S m x / s.d m
      calc _ ≤ lin (u m) x ^ 2 * (mol q ε y + A * ε / (1 + y ^ 2)) := by gcongr; linarith
        _ = lin (u m) x ^ 2 * mol q ε y + lin (u m) x ^ 2 * (A * ε / (1 + y ^ 2)) := by ring
        _ ≤ lin (u m) x ^ 2 * mol q ε y + 2 * exp |lin (u m) x| * (A * ε / (1 + y ^ 2)) := by gcongr
        _ = _ := by ring
    · rw [Ex_add, Ex_mul_left]; gcongr
  nlinarith

end
end Halfspace.Noise.Cross
