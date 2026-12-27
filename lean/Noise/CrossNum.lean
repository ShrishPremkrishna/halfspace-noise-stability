import Noise.CrossShift
import Noise.CrossScalar
import Noise.CrossRep

/-! The numerator: after noise at the root correlation the localized test is the form over √2. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology MeasureTheory
noncomputable section

/-- The flip rate at correlation √r. -/
def rootE (d : ℝ) := (1 - √(1 - 2 * d ^ 2)) / 2

theorem rootE_facts {d : ℝ} (hd2 : d ^ 2 ≤ 1 / 8) :
    0 ≤ rootE d ∧ rootE d ≤ d ^ 2 ∧ 1 - 2 * rootE d = √(1 - 2 * d ^ 2) ∧
      2 * rootE d * (1 - rootE d) = d ^ 2 := by
  have h0 := sq_nonneg d
  have hr : 0 ≤ 1 - 2 * d ^ 2 := by linarith
  have hs := sq_sqrt hr
  have h1 : √(1 - 2 * d ^ 2) ≤ 1 := sqrt_le_one.mpr (by linarith)
  have h2 : 1 - 2 * d ^ 2 ≤ √(1 - 2 * d ^ 2) := by nlinarith [sqrt_nonneg (1 - 2 * d ^ 2)]
  unfold rootE
  exact ⟨by linarith, by linarith, by ring, by nlinarith⟩

variable {n : ℕ → ℕ}

def rate (s : EndSeq n) (m : ℕ) := √(s.ell m) + s.d m + s.ell m

/-- The error of the noised cosine against the residual and a form, at one frequency. -/
theorem num_freq (est : EndEstimates) (q : EndCut) : ∃ K : ℝ, 0 < K ∧
    ∀ {n : ℕ → ℕ} (s : EndSeq n) (m : ℕ), 1 / 2 ≤ endMass (s.a m) (2 * s.b m) → s.d m ^ 2 ≤ 1 / 8 →
    ∀ (u : Fin (n m) → ℝ) (t : ℝ),
      |Ex (fun x => s.res q m x * lin u x * T (√(1 - 2 * s.d m ^ 2)) (fun y => cos (t * s.S m y)) x) -
        exp (-(s.d m * t) ^ 2) * Ex (fun x => s.res q m x * lin u x)| * exp (-(s.d m * t) ^ 2) ≤
      K * (s.b m * √(dot u u)) * rate s m * exp (-((s.d m * t) ^ 2 / 10)) := by
  obtain ⟨C0, hC0, H0⟩ := res_moment est q 0
  obtain ⟨C1, hC1, H1⟩ := res_moment est q 1
  obtain ⟨C2, hC2, H2⟩ := res_two est q
  refine ⟨400 * (4 * C0 + C1 + 8 * C2), by positivity, fun {n} s m hm hd2 u t => ?_⟩
  have hd := s.d_pos m
  have hb := s.b_pos m
  have hl := s.ell_pos m
  obtain ⟨e0, e1, e2, e3⟩ := rootE_facts hd2
  have e18 := e1.trans hd2
  have hρ0 : 0 ≤ 1 - 2 * rootE (s.d m) := by linarith
  have hρ1 : 1 - 2 * rootE (s.d m) ≤ 1 := by linarith
  have M0 := (H0 s m hm).2 u
  have M1 := (H1 s m hm).2 u
  have M2 := H2 s m hm u (angW (s.a m) (rootE (s.d m)) t)
  simp only [pow_zero, mul_one] at M0
  simp only [pow_one] at M1
  set v := |s.d m * t| with hv
  have hv0 : 0 ≤ v := abs_nonneg _
  have hv2 : (s.d m * t) ^ 2 = v ^ 2 := (sq_abs _).symm
  have hw : √(dot (angW (s.a m) (rootE (s.d m)) t) (angW (s.a m) (rootE (s.d m)) t)) ≤
      8 * (v + v ^ 3) * s.b m := by
    apply sqrt_le_iff.mpr ⟨by positivity, _⟩
    refine (angW_sq hd e0 e18 e1).trans ?_
    change 64 * (((s.d m * t) ^ 2 + (s.d m * t) ^ 6) * (s.d m ^ 2 * s.ell m)) ≤ _
    rw [← s.b_sq m, show (s.d m * t) ^ 6 = ((s.d m * t) ^ 2) ^ 3 by ring, hv2]
    nlinarith [show 0 ≤ v ^ 4 * s.b m ^ 2 by positivity]
  have pt (x : Cube (n m)) : |T (√(1 - 2 * s.d m ^ 2)) (fun y => cos (t * s.S m y)) x -
      exp (-(s.d m * t) ^ 2)| ≤ 4 * (v ^ 2 + v ^ 4) * s.ell m + v * √(s.ell m) * |s.S m x / s.b m| +
        |lin (angW (s.a m) (rootE (s.d m)) t) x| := by
    have h1 := modP_error (t := t) (s.unit m) hd e0 e18 e1
    rw [e3] at h1
    have h1' := h1.trans (mul_le_of_le_one_right (mul_nonneg (by norm_num)
      (mul_nonneg (by positivity) hl.le)) (prodM_le_one e0 e18))
    change _ ≤ 4 * (((s.d m * t) ^ 2 + (s.d m * t) ^ 4) * s.ell m) at h1'
    rw [show (s.d m * t) ^ 4 = ((s.d m * t) ^ 2) ^ 2 by ring, hv2] at h1'
    have h2 : T (√(1 - 2 * s.d m ^ 2)) (fun y => cos (t * s.S m y)) x = _ :=
      e2 ▸ T_cos (s.a m) e0 e18 t x
    rw [h2, show exp (-(s.d m * t) ^ 2) = exp (-(s.d m ^ 2 * t ^ 2)) by ring_nf]
    set P := modP (s.a m) (rootE (s.d m)) t
    set Θ := lin (angV (s.a m) (rootE (s.d m)) t) x with hΘ
    set G := exp (-(s.d m ^ 2 * t ^ 2))
    have hG : |G| ≤ 1 := by
      rw [abs_of_pos (exp_pos _)]; exact exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h3 : |cos Θ - 1| ≤ |Θ| := by simpa using abs_cos_sub_cos_le Θ 0
    have h4 : |Θ| ≤ v * √(s.ell m) * |s.S m x / s.b m| +
        |lin (angW (s.a m) (rootE (s.d m)) t) x| := by
      rw [hΘ, lin_angV]
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      rw [abs_mul, abs_of_nonneg hρ0]
      refine (mul_le_of_le_one_left (abs_nonneg _) hρ1).trans_eq ?_
      change |t * s.S m x| = _
      rw [hv, abs_mul, abs_mul, abs_div, abs_of_pos hd, abs_of_pos hb, b_eq]
      have := sqrt_pos.mpr hl
      field_simp
    have split : P * cos Θ - G = (P - G) * cos Θ + G * (cos Θ - 1) := by ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have b1 := mul_le_of_le_one_right (abs_nonneg (P - G)) (abs_cos_le_one Θ)
    have b2 := mul_le_of_le_one_left (abs_nonneg (cos Θ - 1)) hG
    linarith
  have step : |Ex (fun x => s.res q m x * lin u x *
      T (√(1 - 2 * s.d m ^ 2)) (fun y => cos (t * s.S m y)) x) -
        exp (-(s.d m * t) ^ 2) * Ex (fun x => s.res q m x * lin u x)| ≤
      4 * (v ^ 2 + v ^ 4) * s.ell m * (C0 * s.b m * √(dot u u)) +
        v * √(s.ell m) * (C1 * s.b m * √(dot u u)) +
        C2 * s.b m * (√(dot u u) * (8 * (v + v ^ 3) * s.b m)) := by
    rw [← Ex_mul_left, ← Ex_sub]
    calc _ ≤ Ex (fun x => 4 * (v ^ 2 + v ^ 4) * s.ell m * (|s.res q m x| * |lin u x|) +
          v * √(s.ell m) * (|s.res q m x| * |s.S m x / s.b m| * |lin u x|) +
          |s.res q m x| * (|lin u x| * |lin (angW (s.a m) (rootE (s.d m)) t) x|)) := by
          refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
          rw [show ∀ p : ℝ, s.res q m x * lin u x * p - exp (-(s.d m * t) ^ 2) *
            (s.res q m x * lin u x) = s.res q m x * lin u x * (p - exp (-(s.d m * t) ^ 2)) by
              intro p; ring, abs_mul, abs_mul]
          refine (mul_le_mul_of_nonneg_left (pt x) (by positivity)).trans_eq ?_
          ring
      _ ≤ _ := by
          rw [Ex_add, Ex_add, Ex_mul_left, Ex_mul_left]
          refine add_le_add (add_le_add ?_ ?_) (M2.trans ?_) <;> gcongr
  have q1 : v + v ^ 3 ≤ (1 + v ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (v - 1), sq_nonneg (v ^ 2 - v), sq_nonneg v]
  have q2 : v ^ 2 + v ^ 4 ≤ (1 + v ^ 2) ^ 2 := by nlinarith [sq_nonneg v]
  have q3 : v ≤ (1 + v ^ 2) ^ 2 := by linarith [pow_nonneg hv0 3]
  have hbd : s.b m ≤ s.d m := by
    rw [b_eq]; exact mul_le_of_le_one_right hd.le (sqrt_le_one.mpr (s.ell_le m))
  have hsl := sqrt_nonneg (s.ell m)
  have r1 : s.ell m ≤ rate s m := by unfold rate; linarith
  have r2 : √(s.ell m) ≤ rate s m := by unfold rate; linarith
  have r3 : s.b m ≤ rate s m := by unfold rate; linarith
  have hexp : (1 + v ^ 2) ^ 2 * exp (-v ^ 2) ≤ 400 * exp (-(v ^ 2 / 10)) := by
    refine le_trans ?_ (poly_exp (sq_nonneg v))
    gcongr; linarith [sq_nonneg v]
  rw [hv2] at step ⊢
  set U := √(dot u u)
  have hU : 0 ≤ U := sqrt_nonneg _
  set R := rate s m
  have hR : 0 ≤ R := hl.le.trans r1
  set V := (1 + v ^ 2) ^ 2
  have hV : 0 ≤ V := by positivity
  have s1 : 4 * (v ^ 2 + v ^ 4) * s.ell m * (C0 * s.b m * U) ≤ 4 * V * R * (C0 * s.b m * U) := by gcongr
  have s2 : v * √(s.ell m) * (C1 * s.b m * U) ≤ V * R * (C1 * s.b m * U) := by gcongr
  have s3 : C2 * s.b m * (U * (8 * (v + v ^ 3) * s.b m)) ≤ C2 * s.b m * (U * (8 * V * R)) := by gcongr
  calc _ ≤ ((4 * C0 + C1 + 8 * C2) * (s.b m * U) * R * V) * exp (-v ^ 2) := by
        gcongr; linarith
    _ = (4 * C0 + C1 + 8 * C2) * (s.b m * U) * R * (V * exp (-v ^ 2)) := by ring
    _ ≤ (4 * C0 + C1 + 8 * C2) * (s.b m * U) * R * (400 * exp (-(v ^ 2 / 10))) := by gcongr
    _ = _ := by ring

end
end Halfspace.Noise.Cross
