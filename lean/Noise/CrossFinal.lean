import Noise.CrossMain

/-! EndCross: the cross term is linear in the localized form up to o(d ell). -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

theorem gauss_half {d : ℝ} (hd : 0 < d) (hd2 : d ^ 2 ≤ 1 / 8) :
    2 * (2 / π * ∫ t in Set.Ioi (0 : ℝ), gaussQ d t) = k0 / d / √(1 - d ^ 2) := by
  have hp : 0 < 1 - d ^ 2 := by linarith
  have e : (fun t => gaussQ d t) = fun t => exp (-(2 * d ^ 2 * (1 - d ^ 2)) * t ^ 2) := by
    funext t; rw [gaussQ]; ring_nf
  rw [e, integral_gaussian_Ioi]
  have h : √(π / (2 * d ^ 2 * (1 - d ^ 2))) = π / 2 * k0 / d / √(1 - d ^ 2) := by
    rw [sqrt_eq_iff_mul_self_eq_of_pos (by have := k0_pos; have := sqrt_pos.mpr hp; positivity)]
    have k := k0_sq
    have s := sq_sqrt hp.le
    calc _ = (π / 2) ^ 2 * k0 ^ 2 / d ^ 2 / √(1 - d ^ 2) ^ 2 := by ring
      _ = _ := by rw [k, s]; field_simp
  rw [h]
  field_simp

theorem gaussQ_integrable {d : ℝ} (hd : 0 < d) (hd2 : d ^ 2 ≤ 1 / 8) :
    IntegrableOn (gaussQ d) (Set.Ioi 0) := by
  have hp : 0 < 1 - d ^ 2 := by linarith
  have e : gaussQ d = fun t => exp (-(2 * d ^ 2 * (1 - d ^ 2)) * t ^ 2) := by
    funext t; rw [gaussQ]; ring_nf
  rw [e]
  exact (integrable_exp_neg_mul_sq (by positivity)).integrableOn

theorem tail_half {d : ℝ} (hd : 0 < d) : IntegrableOn (fun t => exp (-((d * t) ^ 2 / 10))) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), exp (-((d * t) ^ 2 / 10)) = √(10 * π) / 2 / d := by
  have e : (fun t => exp (-((d * t) ^ 2 / 10))) = fun t => exp (-(d ^ 2 / 10) * t ^ 2) := by
    funext t; ring_nf
  rw [e, integral_gaussian_Ioi, show π / (d ^ 2 / 10) = 10 * π / d ^ 2 by field_simp,
    sqrt_div' _ (sq_nonneg d), sqrt_sq hd.le]
  exact ⟨(integrable_exp_neg_mul_sq (by positivity)).integrableOn, by ring⟩

theorem slope_close {d : ℝ} (hd2 : d ^ 2 ≤ 1 / 8) : |(1 - 2 * d ^ 2) / √(1 - d ^ 2) - 1| ≤ 2 * d ^ 2 := by
  have hp : 0 < 1 - d ^ 2 := by linarith
  have h0 := sqrt_pos.mpr hp
  have hs := sq_sqrt hp.le
  have h1 : √(1 - d ^ 2) ≤ 1 := sqrt_le_one.mpr (by linarith [sq_nonneg d])
  have h2 : 1 - 2 * d ^ 2 ≤ (1 - 2 * d ^ 2) / √(1 - d ^ 2) := by
    rw [le_div_iff₀ h0]; nlinarith
  have h3 : (1 - 2 * d ^ 2) / √(1 - d ^ 2) ≤ 1 := by
    rw [div_le_one h0]; nlinarith [sq_nonneg d]
  rw [abs_le]; constructor <;> linarith

theorem errZ_div (s : EndSeq n) (m : ℕ) :
    errZ s m / s.d m = s.scale m * (√(s.ell m) + s.d m + s.ell m) := by
  have hd := s.d_pos m
  have h := sq_sqrt (s.ell_pos m).le
  have h4 : √(s.ell m) ^ 4 = s.ell m ^ 2 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, h]
  rw [errZ, EndSeq.scale, b_eq, mul_pow, mul_pow, h, h4]
  field_simp

theorem cross_bound (est : EndEstimates) (q : EndCut) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ → ℕ} (s : EndSeq n) (m : ℕ), 1 / 2 ≤ endMass (s.a m) (2 * s.b m) → s.d m ^ 2 ≤ 1 / 8 →
      |s.cross q m - k0 / s.d m * Ex (fun x => s.res q m x * s.S m x)| ≤
        C * (s.scale m * (√(s.ell m) + s.d m + s.ell m)) := by
  obtain ⟨K, hK, H⟩ := freq_bound est q
  obtain ⟨C1, hC1, H1⟩ := res_moment est q 1
  have hk := k0_pos
  refine ⟨2 * (2 / π) * (K * (√(10 * π) / 2)) + 2 * k0 * C1, by positivity, fun {n} s m hm hd2 => ?_⟩
  have hd := s.d_pos m
  have hb := s.b_pos m
  have M1 := S_moment s q m 1 ▸ mul_le_mul_of_nonneg_left (H1 s m hm).1 (pow_pos hb 1).le
  obtain ⟨hΦ, rep⟩ := noise_sine q (s.a m) hb (sq_nonneg (s.d m)) hd2 (s.res q m)
  obtain ⟨ti, tv⟩ := tail_half hd
  set E := Ex (fun x => s.res q m x * s.S m x) with hE
  have hE1 : |E| ≤ C1 * s.b m ^ 2 := by
    refine (abs_Ex_le _).trans ?_
    simp only [pow_one] at M1
    simp only [abs_mul]
    exact M1.trans_eq (by ring)
  have dif := norm_integral_le_of_norm_le (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun t => Ex (fun x => s.res q m x * (q.ψ (s.b m * t) * (modP (s.a m) (s.d m ^ 2) t *
      sin (lin (angV (s.a m) (s.d m ^ 2) t) x)) / t)) - s.r m * E * gaussQ (s.d m) t) (ti.const_mul (K * errZ s m))
    ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht => H s m hm hd2 t ht))
  rw [integral_sub hΦ ((gaussQ_integrable hd hd2).const_mul _), integral_const_mul, integral_const_mul,
    tv, norm_eq_abs] at dif
  have hc : s.cross q m = 2 * Ex (fun x => s.res q m x *
      T (1 - 2 * s.d m ^ 2) (fun y => q.g (lin (s.a m) y / s.b m)) x) := rfl
  rw [hc, rep]
  set I := ∫ t in Set.Ioi (0 : ℝ), Ex (fun x => s.res q m x * (q.ψ (s.b m * t) *
    (modP (s.a m) (s.d m ^ 2) t * sin (lin (angV (s.a m) (s.d m ^ 2) t) x)) / t))
  have g := gauss_half hd hd2
  set J := ∫ t in Set.Ioi (0 : ℝ), gaussQ (s.d m) t
  have sl := slope_close hd2
  have split : 2 * (2 / π * I) - k0 / s.d m * E = 2 * (2 / π) * (I - s.r m * E * J) +
      k0 / s.d m * E * ((1 - 2 * s.d m ^ 2) / √(1 - s.d m ^ 2) - 1) := by
    have : 2 * (2 / π) * (s.r m * E * J) = s.r m * E * (k0 / s.d m / √(1 - s.d m ^ 2)) := by
      rw [← g]; ring
    rw [mul_sub, this, EndSeq.r]; ring
  rw [split]
  have p1 : |2 * (2 / π) * (I - s.r m * E * J)| ≤
      2 * (2 / π) * (K * (√(10 * π) / 2)) * (errZ s m / s.d m) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc _ ≤ 2 * (2 / π) * (K * errZ s m * (√(10 * π) / 2 / s.d m)) := by gcongr
      _ = _ := by ring
  have hscale := s.scale_pos m
  have hl := s.ell_pos m
  have p2 : |k0 / s.d m * E * ((1 - 2 * s.d m ^ 2) / √(1 - s.d m ^ 2) - 1)| ≤
      2 * k0 * C1 * (s.scale m * s.d m) := by
    rw [abs_mul, abs_mul, abs_of_pos (div_pos hk hd)]
    calc _ ≤ k0 / s.d m * (C1 * s.b m ^ 2) * (2 * s.d m ^ 2) := by gcongr
      _ = 2 * k0 * C1 * (s.scale m * s.d m) * s.d m := by
        rw [s.b_sq m, EndSeq.scale]; field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (by nlinarith)
  refine (abs_add_le _ _).trans ((add_le_add p1 p2).trans ?_)
  rw [errZ_div, add_mul]
  gcongr
  linarith [sqrt_nonneg (s.ell m)]

end
end Halfspace.Noise.Cross

namespace Halfspace.Noise

theorem end_cross : EndCross := fun est q {n} s => by
  obtain ⟨C, _, h⟩ := Cross.cross_bound est q
  refine Cross.scale_small s C ?_
  filter_upwards [Cross.mass_eventually est s, Cross.d_eventually s] with m h1 h2
  exact h s m h1 h2

end Halfspace.Noise
