import Noise.RoundInterp

/-! Extension of the slice rule to continuous functions with at most linear growth. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology
noncomputable section
variable {n : ℕ → ℕ} {L : WeakLat n} {A : ∀ m, Finset (Fin (n m))}
  {U V : ∀ m, Cube (n m) → ℝ}

theorem Good.add (hu : Good L A U) (hv : Good L A V) : Good L A fun m x => U m x + V m x := by
  intro j hj q
  have h := (hu j hj q).add (hv j hj q)
  rw [add_zero] at h
  refine h.congr fun m => ?_
  simp only [slT, add_mul, Ex_add]; ring

theorem Good.sub (hu : Good L A U) (hv : Good L A V) : Good L A fun m x => U m x - V m x := by
  intro j hj q
  have h := (hu j hj q).sub (hv j hj q)
  rw [sub_zero] at h
  exact h.congr fun m => (slT_sub _ _ _ _ _ _ _).symm

theorem Good.mul (hu : Good L A U) (c : ℝ) : Good L A fun m x => c * U m x := by
  intro j hj q
  have h := (hu j hj q).const_mul c
  rw [mul_zero] at h
  exact h.congr fun m => (slT_mul _ _ _ _ _ _ _).symm

variable (L) (v : ∀ m, Fin (n m) → ℝ)
  (hv : ∀ m, dot (v m) (v m) ≤ 1)
  (ho : Tendsto (fun m => dot (v m) (L.kr m) / √(L.N m)) atTop (𝓝 0))
  {M : ℕ} (hA : ∀ m, (A m).card ≤ M)

include hv ho hA in
theorem good_continuous (F : ℝ → ℝ) (hF : Continuous F) {B : ℝ} (hB : 0 < B)
    (hg : ∀ x, |F x| ≤ B * (1 + |x|)) :
    Good L A fun m x => F (lin (v m) x) := by
  let P := fun g : ℝ → ℝ => Good L A fun m x => g (lin (v m) x)
  have hconst (a : ℝ) : P (fun _ => a) := by
    simpa only [mul_one] using (good_one L hA).mul a
  have habs (a : ℝ) : P (fun y => |y - a|) := by
    intro j hj q
    simpa only [sub_eq_add_neg] using
      slT_abs L v hv ho (fun _ => j) (fun _ => hj) (L.const_small j)
        (fun _ => -a) |a| (by simp) M A hA q
  have hstep : ∀ g, P g → ∀ a h c : ℝ, P fun y => g y + c * ramp a h y := by
    intro g hG a h c
    have z := Good.add (Good.sub (habs a) (habs (a+h))) (hconst h)
    have h' := Good.add hG ((z.mul (2*h)⁻¹).mul c)
    simpa only [ramp, div_eq_inv_mul] using h'
  intro j hj q
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK, hk⟩ := slT_le L v hv (fun _ => j) A q
  obtain ⟨g, hp, he⟩ := weighted_grid P hconst hstep F hF hB hg
    (show 0 < ε / 2 / K by positivity)
  filter_upwards [hk, Metric.tendsto_nhds.mp (hp j hj q) (ε / 2) (half_pos hε)] with m h1 h2
  have h3 := h1 (fun x => F (lin (v m) x) - g (lin (v m) x)) (ε / 2 / K)
    (by positivity) fun x => he _
  rw [slT_sub, mul_div_cancel₀ _ hK.ne'] at h3
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  have h4 := (abs_sub_abs_le_abs_sub _ _).trans h3
  linarith

include hv in
theorem good_approx (h : Good L A U) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (herr : ∀ᶠ m in atTop, ∀ x, |V m x - U m x| ≤ e m * (1 + (lin (v m) x) ^ 2)) :
    Good L A V := by
  intro j hj q
  obtain ⟨K, hK, hk⟩ := slT_le L v hv (fun _ => j) A q
  have hz : Tendsto (fun m => slT L (fun _ => j) A q m (fun x => V m x - U m x)) atTop (𝓝 0) := by
    have e' := he.const_mul K
    rw [mul_zero] at e'
    refine squeeze_zero_norm' ?_ e'
    filter_upwards [hk, herr] with m hm h1
    have h0 : 0 ≤ e m := nonneg_of_mul_nonneg_left
      ((abs_nonneg _).trans (h1 (fun _ => true))) (by positivity)
    rw [Real.norm_eq_abs]
    exact hm _ _ h0 h1
  have h' := hz.add (h j hj q)
  rw [add_zero] at h'
  exact h'.congr fun m => by rw [slT_sub, sub_add_cancel]

end
end Halfspace.Noise.Round
