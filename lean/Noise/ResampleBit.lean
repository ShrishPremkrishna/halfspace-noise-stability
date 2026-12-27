import Noise.ResampleTaylor

/-! A scalar integration by parts estimate for a biased sign. The Taylor
polynomials of all derivative orders use the same base point. -/
namespace Halfspace.Noise
open Real
noncomputable section

private theorem bit_compare {p C : ℝ} {F G : ℝ → ℝ} (hp : |p| ≤ 1) (hG : bitAvg p G = 0)
    (h : ∀ e : ℝ, |e| = 1 → |F e - G e| ≤ C) : |bitAvg p F| ≤ C := by
  have he : bitAvg p (fun e => F e - G e) = bitAvg p F - bitAvg p G := by unfold bitAvg; ring
  rw [hG, sub_zero] at he
  rw [← he]
  exact abs_bitAvg_le hp h

theorem tilt_bounds {p : ℝ} (hp : |p| ≤ 1) :
    |1-p^2| ≤ 1 ∧ |1-3*p^2| ≤ 2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [sq_abs] at h
  constructor <;> rw [abs_le] <;> constructor <;> nlinarith [sq_nonneg p]

theorem bit_coeff_bounds {p s : ℝ} (hp : |p| ≤ 1) (hs : |s| ≤ 1) (u : ℝ) :
    |s * variance p u| ≤ |u|^2 ∧ |s^2 * skew p u / 2| ≤ |u|^3 ∧
    |s^3 * cumulant p u / 6| ≤ |u|^4 := by
  obtain ⟨h1,h2⟩ := tilt_bounds hp
  simp only [variance, skew, cumulant, abs_mul, abs_pow, abs_div, abs_neg]
  simp only [abs_of_pos (by norm_num : (0:ℝ) < 2), abs_of_pos (by norm_num : (0:ℝ) < 6)]
  constructor
  · calc
      _ ≤ 1 * (1 * |u| ^ 2) := by gcongr
      _ = _ := by ring
  constructor
  · calc
      _ ≤ 1^2 * (2 * 1 * 1 * |u|^3) / 2 := by gcongr
      _ = _ := by ring
  · calc
      _ ≤ 1^3 * (2 * 1 * 2 * |u|^4) / 6 := by gcongr
      _ ≤ _ := by linarith [pow_nonneg (abs_nonneg u) 4]

private theorem term_bound {a b u M d : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (ha : |a| ≤ u) (hb : |b| ≤ M * |d| ^ k) {D : ℝ} (hd : |d| ≤ D) :
    |a*b| ≤ u * (M * D ^ k) := by
  rw [abs_mul]
  have hu := (abs_nonneg _).trans ha
  exact mul_le_mul ha (hb.trans (by gcongr)) (abs_nonneg _) hu

variable {f g j k l : ℝ → ℝ} {p s M : ℝ}

theorem bit_short (hp : |p| ≤ 1) (hs : |s| ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (j y) y)
    (hj : ∀ y, |j y| ≤ M) (u x : ℝ) :
    |bitAvg p (fun e => let d := centered p u e
      d * f (x+s*d) - s * variance p u * g (x+s*d))| ≤ 10 * M * |u|^3 := by
  let P := fun e => let d := centered p u e
    d * (f x + s*d * g x) - s * variance p u * g x
  have hP : bitAvg p P = 0 := by unfold bitAvg P centered variance; ring
  refine bit_compare hp hP fun e he => ?_
  let d := centered p u e
  have hd : |d| ≤ 2*|u| := abs_centered_le hp he u
  have hd' : |s*d| ≤ 2*|u| := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hd
  have h1 := term_bound hM hd (taylor1 hM hf hg hj x (s*d)) hd'
  have h2 := term_bound hM (bit_coeff_bounds hp hs u).1 (taylor0 hM hg hj x (s*d)) hd'
  have heq : d * f (x+s*d) - s * variance p u * g (x+s*d) - P e =
      d * (f (x+s*d) - (f x + s*d * g x)) - s * variance p u * (g (x+s*d) - g x) := by
    unfold P; dsimp only; unfold d; ring
  dsimp only
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private def poly (p u s a b c v d : ℝ) :=
  d * (a + s*d * b + (s*d)^2/2 * c + (s*d)^3/6 * v) -
  s * variance p u * (b + s*d * c + (s*d)^2/2 * v) -
  s^2 * skew p u / 2 * (c + s*d * v) -
  s^3 * cumulant p u / 6 * v

private theorem bit_poly (p u s a b c v : ℝ) :
    bitAvg p (fun e => poly p u s a b c v (centered p u e)) = 0 := by
  unfold bitAvg poly centered variance skew cumulant
  ring

theorem bit_long (hp : |p| ≤ 1) (hs : |s| ≤ 1) (hM : 0 ≤ M)
    (hf : ∀ y, HasDerivAt f (g y) y) (hg : ∀ y, HasDerivAt g (j y) y)
    (hj : ∀ y, HasDerivAt j (k y) y) (hk : ∀ y, HasDerivAt k (l y) y)
    (hl : ∀ y, |l y| ≤ M) (u x : ℝ) :
    |bitAvg p (fun e => let d := centered p u e
      d * f (x+s*d) - s * variance p u * g (x+s*d) -
      s^2 * skew p u / 2 * j (x+s*d) -
      s^3 * cumulant p u / 6 * k (x+s*d))| ≤ 46 * M * |u|^5 := by
  refine bit_compare hp (bit_poly p u s (f x) (g x) (j x) (k x)) fun e he => ?_
  let d := centered p u e
  have hd : |d| ≤ 2*|u| := abs_centered_le hp he u
  have hd' : |s*d| ≤ 2*|u| := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans hd
  obtain ⟨h2,h3,h4⟩ := bit_coeff_bounds hp hs u
  have E1 := term_bound hM hd (taylor3 hM hf hg hj hk hl x (s*d)) hd'
  have E2 := term_bound hM h2 (taylor2 hM hg hj hk hl x (s*d)) hd'
  have E3 := term_bound hM h3 (taylor1 hM hj hk hl x (s*d)) hd'
  have E4 := term_bound hM h4 (taylor0 hM hk hl x (s*d)) hd'
  have heq : d * f (x+s*d) - s * variance p u * g (x+s*d) -
      s^2 * skew p u / 2 * j (x+s*d) - s^3 * cumulant p u / 6 * k (x+s*d) -
      poly p u s (f x) (g x) (j x) (k x) d =
      d * (f (x+s*d) - (f x + s*d * g x + (s*d)^2/2 * j x + (s*d)^3/6 * k x)) -
      s * variance p u * (g (x+s*d) - (g x + s*d * j x + (s*d)^2/2 * k x)) -
      s^2 * skew p u / 2 * (j (x+s*d) - (j x + s*d * k x)) -
      s^3 * cumulant p u / 6 * (k (x+s*d) - k x) := by unfold poly; ring
  dsimp only
  rw [heq]
  have b12 := (abs_sub _ _).trans (add_le_add E1 E2)
  have b123 := (abs_sub _ _).trans (add_le_add b12 E3)
  exact (abs_sub _ _).trans ((add_le_add b123 E4).trans_eq (by ring))

end
end Halfspace.Noise
