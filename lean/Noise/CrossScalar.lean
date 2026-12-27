import Noise.CrossSine

/-! The scalar bookkeeping of the cross term: every error is at most the total in errZ. -/
namespace Halfspace.Noise.Cross
open Real
noncomputable section

theorem poly_exp {v : ℝ} (hv : 0 ≤ v) : (1 + v) ^ 2 * exp (-(v / 5)) ≤ 400 * exp (-(v / 10)) := by
  have h : 1 + v ≤ 20 * exp (v / 20) := by linarith [add_one_le_exp (v / 20)]
  have h2 := pow_le_pow_left₀ (by positivity) h 2
  have e : exp (-(v / 10)) = exp (v / 20) ^ 2 * exp (-(v / 5)) := by
    rw [← exp_natCast_mul, ← exp_add]; congr 1; push_cast; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right h2 (exp_pos (-(v / 5))).le]

variable {P c C0 C1 C3 d b l t u W X Q : ℝ}

private theorem u_poly (u : ℝ) : u + u ^ 3 ≤ (1 + u ^ 2) ^ 2 ∧ 1 + u ^ 2 ≤ (1 + u ^ 2) ^ 2 ∧
    u ^ 2 ≤ (1 + u ^ 2) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (u - 1), sq_nonneg (u ^ 2 - u), sq_nonneg u]
  · nlinarith [sq_nonneg u]
  · nlinarith [sq_nonneg u, sq_nonneg (u ^ 2)]

private theorem four_terms (hP : 0 < P) (hc : 0 < c) (h0 : 0 < C0) (h1 : 0 < C1) (h3 : 0 < C3)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 < l) (ht : 0 < t) (hu : u = d * t) (hX : 0 < X)
    (hQX : Q ≤ X) (hW0 : 0 ≤ W) (hW : W ≤ 8 * (u + u ^ 3) * b) :
    P * (4 * ((u ^ 2 + u ^ 4) * l) * X) / t * (C0 * b) + P * Q / t * (C0 * b * W) +
      P * Q * t ^ 2 * (b ^ 3 * (C3 * b)) + c * (b * t) ^ 2 * Q * (b ^ 1 * (C1 * b)) ≤
    4 * P * C0 * (b * l * d) * ((u + u ^ 3) * X) + 8 * P * C0 * (b ^ 2 * d) * ((1 + u ^ 2) * X) +
      P * C3 * (b ^ 4 / d ^ 2) * (u ^ 2 * X) + c * C1 * (b ^ 4 / d ^ 2) * (u ^ 2 * X) := by
  have hu0 : 0 < u := by rw [hu]; positivity
  have hte : t = u / d := by rw [hu]; field_simp
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · apply le_of_eq; rw [hte]; field_simp
  · calc _ ≤ P * X / t * (C0 * b * (8 * (u + u ^ 3) * b)) := by gcongr
      _ = _ := by rw [hte]; field_simp
  · calc _ ≤ P * X * t ^ 2 * (b ^ 3 * (C3 * b)) := by gcongr
      _ = _ := by rw [hte]; field_simp
  · calc _ ≤ c * (b * t) ^ 2 * X * (b ^ 1 * (C1 * b)) := by gcongr
      _ = _ := by rw [hte]; field_simp

theorem freq_scalar (hP : 0 < P) (hc : 0 < c) (h0 : 0 < C0) (h1 : 0 < C1) (h3 : 0 < C3)
    (hd : 0 < d) (hb : 0 < b) (hl : 0 < l) (ht : 0 < t) (hu : u = d * t) (hX : X = exp (-(u ^ 2 / 5)))
    (hQX : Q ≤ X) (hW0 : 0 ≤ W) (hW : W ≤ 8 * (u + u ^ 3) * b) :
    P * (4 * ((u ^ 2 + u ^ 4) * l) * X) / t * (C0 * b) + P * Q / t * (C0 * b * W) +
      P * Q * t ^ 2 * (b ^ 3 * (C3 * b)) + c * (b * t) ^ 2 * Q * (b ^ 1 * (C1 * b)) ≤
    400 * (12 * P * C0 + P * C3 + c * C1) * (b * l * d + b ^ 2 * d + b ^ 4 / d ^ 2) *
      exp (-(u ^ 2 / 10)) := by
  have hX0 : 0 < X := by rw [hX]; exact exp_pos _
  obtain ⟨p1, p2, p3⟩ := u_poly u
  refine (four_terms hP hc h0 h1 h3 hd hb hl ht hu hX0 hQX hW0 hW).trans ?_
  have hY : (1 + u ^ 2) ^ 2 * X ≤ 400 * exp (-(u ^ 2 / 10)) := by
    rw [hX]; exact poly_exp (sq_nonneg u)
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = 400 * exp (-(u ^ 2 / 10)) := ⟨_, rfl⟩
  rw [← hYd] at hY
  have q1 := (mul_le_mul_of_nonneg_right p1 hX0.le).trans hY
  have q2 := (mul_le_mul_of_nonneg_right p2 hX0.le).trans hY
  have q3 := (mul_le_mul_of_nonneg_right p3 hX0.le).trans hY
  have hY0 : 0 < Y := by rw [hYd]; positivity
  have z1 : 0 < b * l * d := by positivity
  have z2 : 0 < b ^ 2 * d := by positivity
  have z3 : 0 < b ^ 4 / d ^ 2 := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = b * l * d + b ^ 2 * d + b ^ 4 / d ^ 2 := ⟨_, rfl⟩
  have r1 : b * l * d ≤ Z := by linarith
  have r2 : b ^ 2 * d ≤ Z := by linarith
  have r3 : b ^ 4 / d ^ 2 ≤ Z := by linarith
  have hZ0 : 0 ≤ Z := z1.le.trans r1
  have g {k v Q' : ℝ} (hk : 0 < k) (hv : v ≤ Z) (hv0 : 0 < v) (hQ' : Q' ≤ Y) :
      k * v * Q' ≤ k * Z * Y :=
    (mul_le_mul_of_nonneg_left hQ' (mul_pos hk hv0).le).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hk.le) hY0.le)
  refine (add_le_add (add_le_add (add_le_add (g (by positivity) r1 z1 q1)
    (g (by positivity) r2 z2 q2)) (g (by positivity) r3 z3 q3)) (g (by positivity) r3 z3 q3)).trans_eq ?_
  rw [← hZ]
  linear_combination (12 * P * C0 + P * C3 + c * C1) * Z * hYd

end
end Halfspace.Noise.Cross
