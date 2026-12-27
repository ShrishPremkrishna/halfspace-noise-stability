import Noise.CrossScalar

/-! The cross term: (6.2), with an explicit rate. -/
namespace Halfspace.Noise.Cross
open Real Finset Filter Topology MeasureTheory
noncomputable section
variable {n : ℕ → ℕ}

def gaussQ (d t : ℝ) := exp (-(2 * d ^ 2 * (1 - d ^ 2) * t ^ 2))

/-- The size of the error in frequency. -/
def errZ (s : EndSeq n) (m : ℕ) :=
  s.b m * s.ell m * s.d m + s.b m ^ 2 * s.d m + s.b m ^ 4 / s.d m ^ 2

theorem S_moment (s : EndSeq n) (q : EndCut) (m k : ℕ) :
    Ex (fun x => |s.res q m x| * |s.S m x| ^ k) =
      s.b m ^ k * Ex (fun x => |s.res q m x| * |s.S m x / s.b m| ^ k) := by
  rw [← Ex_mul_left]
  refine Ex_congr fun x => ?_
  rw [abs_div, abs_of_pos (s.b_pos m), div_pow, mul_left_comm,
    mul_div_cancel₀ _ (pow_pos (s.b_pos m) k).ne']

theorem freq_bound (est : EndEstimates) (q : EndCut) : ∃ K : ℝ, 0 < K ∧
    ∀ {n : ℕ → ℕ} (s : EndSeq n) (m : ℕ), 1 / 2 ≤ endMass (s.a m) (2 * s.b m) → s.d m ^ 2 ≤ 1 / 8 →
    ∀ t : ℝ, 0 < t →
      |Ex (fun x => s.res q m x * (q.ψ (s.b m * t) * (modP (s.a m) (s.d m ^ 2) t *
          sin (lin (angV (s.a m) (s.d m ^ 2) t) x)) / t)) -
        s.r m * Ex (fun x => s.res q m x * s.S m x) * gaussQ (s.d m) t| ≤
      K * errZ s m * exp (-((s.d m * t) ^ 2 / 10)) := by
  obtain ⟨P, c, hP, hc, h1, -, h3⟩ := cut_bounds q
  obtain ⟨C0, hC0, H0⟩ := res_moment est q 0
  obtain ⟨C1, hC1, H1⟩ := res_moment est q 1
  obtain ⟨C3, hC3, H3⟩ := res_moment est q 3
  refine ⟨400 * (12 * P * C0 + P * C3 + c * C1), by positivity, fun {n} s m hm hd2 t ht => ?_⟩
  have hd := s.d_pos m
  have hb := s.b_pos m
  have hl := s.ell_pos m
  have hz := s.b_sq m
  have M0 := (H0 s m hm).1
  have M0' := (H0 s m hm).2
  have M1 := S_moment s q m 1 ▸ mul_le_mul_of_nonneg_left (H1 s m hm).1 (pow_pos hb 1).le
  have M3 := S_moment s q m 3 ▸ mul_le_mul_of_nonneg_left (H3 s m hm).1 (pow_pos hb 3).le
  simp only [pow_zero, mul_one] at M0 M0'
  have hrp : 0 < s.r m := s.r_pos m
  have hr1 : s.r m ≤ 1 := by unfold EndSeq.r; nlinarith
  set a := s.a m
  set d := s.d m
  set b := s.b m
  set l := s.ell m with hldef
  set D := s.res q m
  set S := s.S m
  set u := d * t with hu
  have hu0 : 0 < u := by positivity
  set w := angW a (d ^ 2) t
  have hw : √(dot w w) ≤ 8 * (u + u ^ 3) * b := by
    apply sqrt_le_iff.mpr ⟨by positivity, _⟩
    refine (angW_sq hd (sq_nonneg _) hd2 le_rfl).trans ?_
    change 64 * ((u ^ 2 + u ^ 6) * (d ^ 2 * l)) ≤ _
    rw [← hz]
    nlinarith [show 0 ≤ u ^ 4 * b ^ 2 by positivity]
  set Q := gaussQ d t with hQ
  have hQ0 : 0 ≤ Q := (exp_pos _).le
  set X := exp (-(u ^ 2 / 5)) with hX
  have hX0 : 0 < X := exp_pos _
  have hQX : Q ≤ X := by
    rw [hQ, gaussQ, hX, exp_le_exp, neg_le_neg_iff, hu]
    nlinarith [show 0 ≤ (d * t) ^ 2 by positivity, show 0 ≤ (d * t) ^ 2 * (1 / 8 - d ^ 2) from
      mul_nonneg (sq_nonneg _) (by linarith)]
  set A := 4 * ((u ^ 2 + u ^ 4) * l) * X with hA
  have hA0 : 0 ≤ A := by positivity
  have hR : q.ψ (b * t) ≠ 0 → |modP a (d ^ 2) t - Q| ≤ A := fun h => by
    have hbt : |b * t| < 1 / 100 := by
      by_contra h'; exact h (q.support _ (not_lt.mp h'))
    rw [abs_mul, abs_of_pos hb] at hbt
    refine (modP_error (s.unit m) hd (sq_nonneg _) hd2 le_rfl).trans ?_
    exact mul_le_mul_of_nonneg_left (prodM_decay hd2 hm (by linarith))
      (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hl.le))
  have pt (x : Cube (n m)) := integrand_error (S := S x) (w := lin w x) ht (h1 (b * t)) (h3 (b * t))
    hR hQ0 hrp.le hr1 hA0
  have step : |Ex (fun x => D x * (q.ψ (b * t) * (modP a (d ^ 2) t *
      sin (lin (angV a (d ^ 2) t) x)) / t)) - s.r m * Ex (fun x => D x * S x) * Q| ≤
      P * A / t * (C0 * b) + P * Q / t * (C0 * b * √(dot w w)) + P * Q * t ^ 2 * (b ^ 3 * (C3 * b)) +
        c * (b * t) ^ 2 * Q * (b ^ 1 * (C1 * b)) := by
    have e : Ex (fun x => D x * (q.ψ (b * t) * (modP a (d ^ 2) t *
        sin (lin (angV a (d ^ 2) t) x)) / t)) - s.r m * Ex (fun x => D x * S x) * Q =
        Ex (fun x => D x * (q.ψ (b * t) * (modP a (d ^ 2) t *
          sin (s.r m * (t * S x) + lin w x)) / t - s.r m * S x * Q)) := by
      rw [mul_assoc, ← Ex_mul_right, ← Ex_mul_left, ← Ex_sub]
      refine Ex_congr fun x => ?_
      rw [lin_angV]
      change _ = D x * (q.ψ (b * t) * (modP a (d ^ 2) t *
          sin ((1 - 2 * d ^ 2) * (t * lin a x) + lin w x)) / t - s.r m * S x * Q)
      ring
    rw [e]
    calc _ ≤ Ex (fun x => P * A / t * |D x| + P * Q / t * (|D x| * |lin w x|) +
          P * Q * t ^ 2 * (|D x| * |S x| ^ 3) + c * (b * t) ^ 2 * Q * (|D x| * |S x| ^ 1)) := by
          refine (abs_Ex_le _).trans (Ex_mono fun x => ?_)
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_left (pt x) (abs_nonneg _)).trans_eq ?_
          ring
      _ ≤ _ := by
          rw [Ex_add, Ex_add, Ex_add, Ex_mul_left, Ex_mul_left, Ex_mul_left, Ex_mul_left]
          gcongr
          exact M0' w
  exact step.trans (freq_scalar hP hc hC0 hC1 hC3 hd hb hl ht hu hX hQX (sqrt_nonneg _) hw)

end
end Halfspace.Noise.Cross
