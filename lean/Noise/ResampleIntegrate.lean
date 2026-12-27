import Noise.ResampleMix

/-! Integrate the conditional comparison by subtracting the leading primitive. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {t s C R m : ℝ}

private theorem abs_unit {x : ℝ} (h : x ∈ Set.Icc (0:ℝ) 1) : |x| ≤ 1 := by
  rw [abs_of_nonneg h.1]; exact h.2

theorem mix_short (hc : 0 < C) (ht : 0 ≤ t) (ht' : t^2 < 1) (h : HeatBound t C)
    (j : ℕ) (hj : j ≤ 4) (a : ℝ) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1)
    (x : Cube n) (hs : s ∈ Set.Icc (0:ℝ) 1) :
    |mix j t a u x s - mix j t a u x 0| ≤ 10 * (C * t^(j+3)) * √(mass4 u) := by
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht]; nlinarith
  refine mvt_unit (g := mixD j t a u x) (fun _ hv => mix_deriv _ _ _ _ ht' (abs_unit hv))
    (fun v hv => ?_) hs
  let b := t^2 * lin u x - a
  exact resample_sum_short ht1 (abs_unit hv) (by positivity : 0 ≤ C * t^(j+3))
    (heat_spatial (j+1) t b v) (heat_spatial (j+2) t b v)
    (fun y => h (j+3) (by omega) (by omega) b v y (abs_unit hv)) u hu x

theorem mix_long_deriv (hc : 0 < C) (ht : 0 ≤ t) (ht' : t^2 < 1) (h : HeatBound t C)
    (a : ℝ) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hm : ∀ i, |u i| ≤ m)
    (x : Cube n) (hs : |s| ≤ 1) :
    |mixD 0 t a u x s + s^2 * (t * (1-t^2) * Z u x) * mix 3 t a u x s +
      s^3 * ((1-t^2) * (1-3*t^2) * mass4 u / 3) * mix 4 t a u x s| ≤
      46 * (C * t^5) * (m * mass4 u) := by
  have ht1 : |t| ≤ 1 := by rw [abs_of_nonneg ht]; nlinarith
  let b := t^2 * lin u x - a
  exact resample_sum_long ht1 hs (by positivity : 0 ≤ C * t^5)
    (heat_spatial 1 t b s) (heat_spatial 2 t b s) (heat_spatial 3 t b s) (heat_spatial 4 t b s)
    (fun y => h 5 (by decide) (by decide) b s y hs) u hu hm x

private theorem integrate_corrections {f g u v : ℝ → ℝ} {A B S U V : ℝ}
    (hf : ∀ s ∈ Set.Icc (0:ℝ) 1, HasDerivAt f (g s) s)
    (he : ∀ s ∈ Set.Icc (0:ℝ) 1, |g s + s^2 * A * u s + s^3 * B * v s| ≤ S)
    (hu : ∀ s ∈ Set.Icc (0:ℝ) 1, |u s - u 0| ≤ U)
    (hv : ∀ s ∈ Set.Icc (0:ℝ) 1, |v s - v 0| ≤ V) :
    |f 1 - f 0 + A/3 * u 0 + B/4 * v 0| ≤ S + |A| * U + |B| * V := by
  let F := fun s => f s + s^3/3 * A * u 0 + s^4/4 * B * v 0
  let G := fun s => g s + s^2 * A * u 0 + s^3 * B * v 0
  have hd (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : HasDerivAt F (G s) s := by
    have h := hasDerivAt_id' s
    refine (((hf s hs).add ((((h.pow 3).div_const 3).mul_const A).mul_const (u 0))).add
      ((((h.pow 4).div_const 4).mul_const B).mul_const (v 0))).congr_deriv ?_
    unfold G; push_cast; ring
  have hG (s) (hs : s ∈ Set.Icc (0:ℝ) 1) : |G s| ≤ S + |A| * U + |B| * V := by
    have ht (D z W : ℝ) (hz : |z| ≤ W) (j : ℕ) : |s^j * D * z| ≤ |D| * W := by
      rw [abs_mul, abs_mul, abs_pow]
      exact mul_le_mul (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (abs_unit hs)))
        hz (abs_nonneg _) (abs_nonneg _)
    have h1 := ht A _ _ (hu s hs) 2
    have h2 := ht B _ _ (hv s hs) 3
    rw [show G s = g s + s^2*A*u s + s^3*B*v s -
        s^2*A*(u s-u 0) - s^3*B*(v s-v 0) by unfold G; ring]
    exact (abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add (he s hs) h1)) h2)
  rw [show f 1 - f 0 + A/3 * u 0 + B/4 * v 0 = F 1 - F 0 by unfold F; ring]
  exact mvt_unit hd hG (by simp)

theorem mix_expansion (hc : 0 < C) (ht : 0 ≤ t) (ht' : t^2 < 1) (h : HeatBound t C)
    (a : ℝ) (u : Fin n → ℝ) (hu : ∑ i, u i ^ 2 = 1) (hm : ∀ i, |u i| ≤ m) (x : Cube n) :
    |mix 0 t a u x 1 - mix 0 t a u x 0 +
      (t * (1-t^2) * Z u x)/3 * mix 3 t a u x 0 +
      ((1-t^2) * (1-3*t^2) * mass4 u / 3)/4 * mix 4 t a u x 0| ≤
      46 * (C * t^5) * (m * mass4 u) +
      |t * (1-t^2) * Z u x| * (10 * (C * t^6) * √(mass4 u)) +
      |(1-t^2) * (1-3*t^2) * mass4 u / 3| * (10 * (C * t^7) * √(mass4 u)) :=
  integrate_corrections (g := mixD 0 t a u x)
    (fun _ hv => mix_deriv _ _ _ _ ht' (abs_unit hv))
    (fun _ hv => mix_long_deriv hc ht ht' h a u hu hm x (abs_unit hv))
    (fun _ hv => mix_short hc ht ht' h 3 (by decide) a u hu x hv)
    (fun _ hv => mix_short hc ht ht' h 4 (by decide) a u hu x hv)

end
end Halfspace.Noise
