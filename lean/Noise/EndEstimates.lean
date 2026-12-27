import Noise.EndBump
import Noise.EndDamping
import Noise.EndSplit

/-! Uniform weighted concentration at all scales with sufficient small-bit mass. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {M c t d : ℝ}

private theorem freq_range (hc : 0 < c) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    |t / (2 * c)| * (2 * c) ≤ 1 := by
  rw [abs_of_nonneg (div_nonneg ht.1 (by positivity)), div_mul_cancel₀ t (by positivity)]
  exact ht.2

private theorem exp_range (hc : 0 < c) (hd : 0 < d) (t : ℝ) :
    exp (-(d ^ 2 * (t / (2 * c)) ^ 2 / 16)) ≤
      exp (-((1 / (8 * (c / d))) ^ 2 / 2) * t ^ 2) := by
  rw [exp_le_exp]
  field_simp
  nlinarith [sq_nonneg (d * t)]

private theorem angled (x y c t : ℝ) :
    (x - y) * (t / (2 * c)) = t * ((x - y) / c / 2) := by ring

theorem tilted_cauchy (a v : Fin n → ℝ) (y : ℝ) (hc : 0 < c)
    (hm : 1 / 2 ≤ endMass a (2 * c)) (hv : dot v v ≤ M) :
    Ex (fun x => exp (lin v x) / (1 + |(lin a x - y) / c| ^ 2)) ≤
      32 * exp (exp M * M / 2) * √(π / 2) * c := by
  let w (x : Cube n) := exp (lin v x) / 2 ^ n
  let X (x : Cube n) := (lin a x - y) / c
  have hw (x : Cube n) : 0 ≤ w x := by unfold w; positivity
  have he (F : ℝ → ℝ) : ∑ x, w x * F (X x) = Ex (fun x => exp (lin v x) * F (X x)) := by
    simp only [w, div_mul_eq_mul_div, ← sum_div, Ex]
  have h (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∑ x, w x * cos (t * (X x / 2)) ≤
      exp (exp M * M / 2) * exp (-((1 / (8 * c)) ^ 2 / 2) * t ^ 2) := by
    rw [he (fun u => cos (t * (u / 2)))]
    have h1 := tilted_damping a v y hm hv (freq_range hc ht)
    simp only [angled] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
    simpa using exp_range hc one_pos t
  have hh := end_concentration w X hw (exp_pos _).le (by positivity) h
  rw [show (fun x => w x / (1 + |X x| ^ 2)) = fun x => w x * (1 / (1 + |X x| ^ 2))
    by funext; ring, he (fun u => 1 / (1 + |u| ^ 2))] at hh
  simp only [X, one_div, ← div_eq_mul_inv] at hh
  exact hh.trans_eq (by ring)

theorem tilted_abs_cauchy (a v : Fin n → ℝ) (y : ℝ) (hc : 0 < c)
    (hm : 1 / 2 ≤ endMass a (2 * c)) (hv : dot v v ≤ M) :
    Ex (fun x => exp |lin v x| / (1 + |(lin a x - y) / c| ^ 2)) ≤
      64 * exp (exp M * M / 2) * √(π / 2) * c := by
  have h1 := tilted_cauchy a v y hc hm hv
  have h2 := tilted_cauchy a (-v) y hc hm (M := M) (by simpa [dot] using hv)
  refine le_trans ?_ ((add_le_add h1 h2).trans_eq (by ring))
  rw [← Ex_add]
  refine Ex_mono fun x => ?_
  rw [← add_div, show lin (-v) x = -lin v x by simp [lin]]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rcases abs_choice (lin v x) with h | h <;> rw [h] <;> linarith [exp_pos (lin v x), exp_pos (-lin v x)]

theorem sparse_cauchy (a : Fin n → ℝ) (y : ℝ) (hd : 0 < d) (hd' : d ^ 2 ≤ 1 / 2)
    (hc : 0 < c) (hm : 1 / 2 ≤ endMass a (2 * c)) :
    sparseMean a d (fun x => 1 / (1 + |(x - y) / c| ^ 2)) ≤ 32 * √(π / 2) * (c / d) := by
  let w (z : Cube n × Cube n) := maskWeight d z.1 / 2 ^ n
  let X (z : Cube n × Cube n) := (lin (maskVec a z.1) z.2 - y) / c
  have hw (z : Cube n × Cube n) : 0 ≤ w z :=
    div_nonneg (maskWeight_nonneg (by linarith) _) (by positivity)
  have he (F : ℝ → ℝ) : ∑ z, w z * F (X z) = sparseMean a d (fun x => F ((x - y) / c)) := by
    simp only [w, X, Fintype.sum_prod_type, div_mul_eq_mul_div, ← sum_div, ← mul_sum,
      sparseMean, Ex, ← mul_div_assoc]
  have h (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ∑ z, w z * cos (t * (X z / 2)) ≤
      1 * exp (-((1 / (8 * (c / d))) ^ 2 / 2) * t ^ 2) := by
    rw [he (fun u => cos (t * (u / 2))), one_mul]
    have h1 := sparse_damping a d y hd' hm (freq_range hc ht)
    simp only [angled] at h1
    exact h1.trans (exp_range hc hd t)
  have hh := end_concentration w X hw zero_le_one (by positivity) h
  rw [show (fun x => w x / (1 + |X x| ^ 2)) = fun x => w x * (1 / (1 + |X x| ^ 2))
    by funext; ring, he (fun u => 1 / (1 + |u| ^ 2))] at hh
  exact hh.trans_eq (by ring)

theorem end_estimates : EndEstimates where
  split s := s.split_bounds
  remainder := ⟨1 / 100, by norm_num, R4_lower⟩
  sparse_cos := sparse_cos
  tilted M := ⟨64 * exp (exp M * M / 2) * √(π / 2), by positivity,
    fun a v _ y hc hm hv => tilted_abs_cauchy a v y hc hm hv⟩
  sparse := ⟨32 * √(π / 2), by positivity,
    fun a _ _ y hd hd' hc hm => sparse_cauchy a y hd hd' hc hm⟩

end
end Halfspace.Noise
