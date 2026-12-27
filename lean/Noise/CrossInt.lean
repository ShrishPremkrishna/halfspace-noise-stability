import Noise.CrossNum

/-! The noised localized test against the residual, with a rate. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology MeasureTheory
noncomputable section

theorem bump_rep {k : ℕ} (D : Cube k → ℝ) (a : Fin k → ℝ) (ρ δ : ℝ) :
    Integrable (fun w : ℝ => Ex (fun x => D x * T ρ (fun y => cos (w / δ * lin a y)) x) *
      exp (-w ^ 2 / 2)) ∧
    √(2 * π) * Ex (fun x => D x * T ρ (fun y => g0 (lin a y / δ)) x) =
      ∫ w : ℝ, Ex (fun x => D x * T ρ (fun y => cos (w / δ * lin a y)) x) * exp (-w ^ 2 / 2) := by
  have i0 (r : ℝ) : Integrable fun w : ℝ => cos (w * r) * exp (-w ^ 2 / 2) := by
    refine gauss_integrable.mono' (by fun_prop) (.of_forall fun w => ?_)
    rw [norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_of_le_one_left (exp_pos _).le (abs_cos_le_one _)
  have i1 (y : Cube k) : Integrable fun w : ℝ => T ρ D y * (cos (w * (lin a y / δ)) * exp (-w ^ 2 / 2)) :=
    (i0 (lin a y / δ)).const_mul (T ρ D y)
  have e (w : ℝ) : Ex (fun x => D x * T ρ (fun y => cos (w / δ * lin a y)) x) * exp (-w ^ 2 / 2) =
      Ex fun y => T ρ D y * (cos (w * (lin a y / δ)) * exp (-w ^ 2 / 2)) := by
    rw [T_adj, ← Ex_mul_right]
    exact Ex_congr fun y => by rw [show w / δ * lin a y = w * (lin a y / δ) by ring]; ring
  simp only [e]
  constructor
  · simp only [Ex]
    exact (integrable_finsetSum _ fun y _ => i1 y).div_const _
  · rw [← Ex_int _ i1, T_adj, ← Ex_mul_left]
    refine Ex_congr fun y => ?_
    rw [integral_const_mul, line_cos]; ring

variable {n : ℕ → ℕ}

theorem num_bump (est : EndEstimates) (q : EndCut) : ∃ K : ℝ, 0 < K ∧
    ∀ {n : ℕ → ℕ} (s : EndSeq n) (m : ℕ), 1 / 2 ≤ endMass (s.a m) (2 * s.b m) → s.d m ^ 2 ≤ 1 / 8 →
    ∀ u : Fin (n m) → ℝ,
      |Ex (fun x => s.res q m x * lin u x *
          T (√(1 - 2 * s.d m ^ 2)) (fun y => g0 (s.S m y / (√2 * s.d m))) x) -
        Ex (fun x => s.res q m x * lin u x) / √2| ≤ K * (s.b m * √(dot u u)) * rate s m := by
  obtain ⟨K, hK, H⟩ := num_freq est q
  have hi : Integrable fun w : ℝ => exp (-(1 / 20) * w ^ 2) := integrable_exp_neg_mul_sq (by norm_num)
  refine ⟨K * ((∫ w : ℝ, exp (-(1 / 20) * w ^ 2)) + 1), ?_, fun {n} s m hm hd2 u => ?_⟩
  · have : 0 ≤ ∫ w : ℝ, exp (-(1 / 20) * w ^ 2) := integral_nonneg fun _ => (exp_pos _).le
    positivity
  have hd := s.d_pos m
  have hl := s.ell_pos m
  have hb := s.b_pos m
  have h2 : 0 < √(2 : ℝ) := by positivity
  obtain ⟨i1, r⟩ := bump_rep (fun x => s.res q m x * lin u x) (s.a m) (√(1 - 2 * s.d m ^ 2)) (√2 * s.d m)
  set E := Ex (fun x => s.res q m x * lin u x) with hE
  have dt (w : ℝ) : (s.d m * (w / (√2 * s.d m))) ^ 2 = w ^ 2 / 2 := by
    rw [show s.d m * (w / (√2 * s.d m)) = w / √2 by field_simp, div_pow, sq_sqrt (by norm_num)]
  have i2 : Integrable fun w : ℝ => E * exp (-1 * w ^ 2) :=
    (integrable_exp_neg_mul_sq one_pos).const_mul _
  have b := norm_integral_le_of_norm_le (hi.const_mul (K * (s.b m * √(dot u u)) * rate s m))
    (f := fun w => Ex (fun x => s.res q m x * lin u x * T (√(1 - 2 * s.d m ^ 2))
      (fun y => cos (w / (√2 * s.d m) * lin (s.a m) y)) x) * exp (-w ^ 2 / 2) - E * exp (-1 * w ^ 2))
    (.of_forall fun w => ?_)
  · rw [integral_sub i1 i2, ← r, integral_const_mul, integral_gaussian, integral_const_mul,
      norm_eq_abs, div_one] at b
    set I := ∫ w : ℝ, exp (-(1 / 20) * w ^ 2)
    have hI : 0 ≤ I := integral_nonneg fun _ => (exp_pos _).le
    have hp : 1 ≤ √(2 * π) := one_le_sqrt.mpr (by linarith [pi_gt_three])
    have hspi : √π = √(2 * π) / √2 := by rw [sqrt_mul (by norm_num)]; field_simp
    set A := Ex (fun x => s.res q m x * lin u x *
      T (√(1 - 2 * s.d m ^ 2)) (fun y => g0 (lin (s.a m) y / (√2 * s.d m))) x)
    change |A - E / √2| ≤ _
    have e : √(2 * π) * A - E * √π = √(2 * π) * (A - E / √2) := by rw [hspi]; ring
    rw [e, abs_mul, abs_of_pos (by linarith)] at b
    have hR : 0 ≤ K * (s.b m * √(dot u u)) * rate s m := by unfold rate; positivity
    calc _ ≤ √(2 * π) * |A - E / √2| := le_mul_of_one_le_left (abs_nonneg _) hp
      _ ≤ _ := b
      _ ≤ _ := by nlinarith
  · have k := H s m hm hd2 u (w / (√2 * s.d m))
    rw [dt] at k
    rw [norm_eq_abs, show exp (-(1 / 20) * w ^ 2) = exp (-(w ^ 2 / 2 / 10)) by congr 1; ring]
    refine le_trans (le_of_eq ?_) k
    rw [← abs_of_pos (exp_pos (-(w ^ 2 / 2))), ← abs_mul, abs_of_pos (exp_pos (-(w ^ 2 / 2))),
      sub_mul, mul_right_comm, ← exp_add, neg_div, show -(w ^ 2 / 2) + -(w ^ 2 / 2) = -1 * w ^ 2 by ring,
      mul_comm (exp _) (Ex _)]
    rfl

/-- The numerator with the form inside the noise operator. -/
theorem num_bound (est : EndEstimates) (q : EndCut) : ∃ K : ℝ, 0 < K ∧
    ∀ {n : ℕ → ℕ} (s : EndSeq n) (m : ℕ), 1 / 2 ≤ endMass (s.a m) (2 * s.b m) → s.d m ^ 2 ≤ 1 / 8 →
    ∀ u : Fin (n m) → ℝ,
      |Ex (fun x => s.res q m x *
          T (√(1 - 2 * s.d m ^ 2)) (fun y => lin u y * g0 (s.S m y / (√2 * s.d m))) x) -
        Ex (fun x => s.res q m x * lin u x) / √2| ≤ K * (s.b m * √(dot u u)) * rate s m := by
  obtain ⟨K, hK, H⟩ := num_bump est q
  obtain ⟨C, hC, H0⟩ := res_moment est q 0
  refine ⟨K + 5 * C, by positivity, fun {n} s m hm hd2 u => ?_⟩
  have hd := s.d_pos m
  have hl := s.ell_pos m
  have hb := s.b_pos m
  rcases (dot_self_nonneg u).eq_or_lt with h0 | h0
  · rw [(dot_self_eq_zero u).mp h0.symm]; simp [T, Ex]
  have hU := sqrt_pos.mpr h0
  have hUs := sq_sqrt h0.le
  obtain ⟨M0, M1⟩ := H0 s m hm
  have M1 := M1 u
  simp only [pow_zero, mul_one] at M0 M1
  have k := H s m hm hd2 u
  obtain ⟨e0, e1, e2, e3⟩ := rootE_facts hd2
  set ρ := √(1 - 2 * s.d m ^ 2) with hρ
  have hρa : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [sqrt_nonneg (1 - 2 * s.d m ^ 2)], by linarith⟩
  have hρs : ρ ^ 2 = 1 - 2 * s.d m ^ 2 := sq_sqrt (by linarith)
  set U := √(dot u u)
  set B := fun y : Cube (n m) => g0 (s.S m y / (√2 * s.d m))
  have pt (x : Cube (n m)) : |T ρ (fun y => lin u y * B y) x - lin u x * T ρ B x| ≤
      5 / 2 * (s.d m * U + s.d m ^ 2 * |lin u x|) := by
    have e : T ρ (fun y => lin u y * B y) x - lin u x * T ρ B x =
        T ρ (fun y => (lin u y - lin u x) * B y) x := by
      rw [← T_mul', T, T, T, ← Ex_sub]; exact Ex_congr fun y => by ring
    rw [e]
    refine (abs_T_le hρa _ x).trans ((T_mono hρa (fun y => ?_) x).trans
      (T_abs_le hρa (fun y => lin u y - lin u x) x (by positivity) ?_))
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (g0_le _)
    · rw [T_move, hρs, ← hUs, ← sq_abs (lin u x)]
      have h1 : (1 - ρ) ^ 2 ≤ (2 * s.d m ^ 2) ^ 2 :=
        pow_le_pow_left₀ (by linarith [(abs_le.mp hρa).2]) (by linarith) 2
      have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg |lin u x|)
      have h3 : 0 ≤ s.d m * U * (s.d m ^ 2 * |lin u x|) := by positivity
      nlinarith [sq_nonneg (s.d m * U)]
  have a : |Ex (fun x => s.res q m x * T ρ (fun y => lin u y * B y) x) -
      Ex (fun x => s.res q m x * lin u x * T ρ B x)| ≤ 5 * C * (s.b m * U) * s.d m := by
    rw [← Ex_sub]
    calc _ ≤ Ex (fun x => 5 / 2 * s.d m * U * |s.res q m x| +
          5 / 2 * s.d m ^ 2 * (|s.res q m x| * |lin u x|)) := by
          refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
          rw [show s.res q m x * T ρ (fun y => lin u y * B y) x - s.res q m x * lin u x * T ρ B x =
            s.res q m x * (T ρ (fun y => lin u y * B y) x - lin u x * T ρ B x) by ring, abs_mul]
          exact (mul_le_mul_of_nonneg_left (pt x) (abs_nonneg _)).trans_eq (by ring)
      _ ≤ 5 / 2 * s.d m * U * (C * s.b m) + 5 / 2 * s.d m ^ 2 * (C * s.b m * U) := by
          rw [Ex_add, Ex_mul_left, Ex_mul_left]; gcongr
      _ ≤ _ := by
          have : s.d m ≤ 1 := by nlinarith
          have h3 : 0 ≤ C * s.b m * U * s.d m := by positivity
          nlinarith [mul_le_mul_of_nonneg_left this h3]
  have r1 : s.d m ≤ rate s m := by unfold rate; linarith [sqrt_nonneg (s.ell m)]
  have a' := a.trans (mul_le_mul_of_nonneg_left r1 (by positivity : 0 ≤ 5 * C * (s.b m * U)))
  have t := (abs_sub_le (Ex (fun x => s.res q m x * T ρ (fun y => lin u y * B y) x))
    (Ex (fun x => s.res q m x * lin u x * T ρ B x)) (Ex (fun x => s.res q m x * lin u x) / √2)).trans
      (add_le_add a' k)
  exact t.trans_eq (by ring)

end
end Halfspace.Noise.Cross
