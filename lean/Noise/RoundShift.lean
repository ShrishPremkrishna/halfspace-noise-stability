import Noise.RoundModify

/-! A change of origin in the odd two-half case. -/
namespace Halfspace.Noise.Round
open Real Filter Finset Topology

lemma sd_add_one (y : ℝ) : sd 0 (y+1) = sd 1 y := by
  apply le_antisymm
  · refine (sd0_le _ (round (y/2))).trans_eq ?_
    simp only [sd, one_ne_zero, ite_false]
    congr 1; ring
  · refine (sd1_le _ ⌊(y+1)/2⌋).trans_eq ?_
    simp only [sd, ite_true]
    congr 1; ring

lemma sd_shift {N : ℕ} (w : Fin N → ℝ) (i : Fin N) (t : ℤ)
    (ht : t = 1 ∨ t = -1) (x : Cube N) :
    sd 0 (lin (w - Pi.single i (t : ℝ)) x) = sd 1 (lin w x) := by
  have he : lin (Pi.single i (t : ℝ)) x = (t : ℝ) * sg (x i) := by simp [lin, Pi.single_apply]
  rw [lin_sub, he]
  have h : (t : ℝ) * sg (x i) = 1 ∨ (t : ℝ) * sg (x i) = -1 := by
    rcases ht with rfl | rfl <;> cases x i <;> norm_num [sg]
  rcases h with h | h
  · rw [h, ← sd_neg 0, neg_sub, sub_eq_neg_add, sd_add_one, sd_neg]
  · rw [h, sub_neg_eq_add, sd_add_one]

variable {n : ℕ → ℕ} {s : EndSeq n}

theorem WeakLat.flip (L : WeakLat n) (hp : L.p = 1) (i : ∀ m, Fin (n m))
    (s : ℕ → ℤ) (hs : ∀ m, s m = 1 ∨ s m = -1) :
    ∃ L' : WeakLat n, L'.p = 0 ∧ (∀ m, L'.kr m = L.kr m + Pi.single (i m) (s m : ℝ)) ∧
      Tendsto (fun m => L'.N m / L.N m) atTop (𝓝 1) := by
  obtain ⟨L', hk', hp', hN'⟩ := L.modify (fun m => L.k m + Pi.single (i m) (s m)) 0 1
    (fun m => by
      refine card_le_one.2 fun l hl l' hl' => ?_
      have h3 : ∀ l ∈ ({l | (L.k m + Pi.single (i m) (s m) : Fin (n m) → ℤ) l ≠ L.k m l} : Finset (Fin (n m))), l = i m := fun l hl => by
        by_contra hc
        exact (mem_filter.1 hl).2 (by simp [hc])
      rw [h3 l hl, h3 l' hl'])
    (fun m l => by
      have h3 : |(Pi.single (i m) (s m) : Fin (n m) → ℤ) l| ≤ 1 := by
        by_cases hl : l = i m
        · subst hl; rcases hs m with e | e <;> simp [e]
        · simp [hl]
      have h4 := abs_add_le (L.k m l) ((Pi.single (i m) (s m) : Fin (n m) → ℤ) l)
      simp only [Pi.add_apply, Nat.cast_one]; omega)
    (fun m => by
      have h3 := L.par m
      rw [hp] at h3
      simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ite_true]
      rcases hs m with e | e <;> rw [e] <;> simp at h3 ⊢ <;> omega)
  have hkr : ∀ m, L'.kr m = L.kr m + Pi.single (i m) (s m : ℝ) := fun m => by
    funext l
    simp only [WeakLat.kr, hk', Pi.add_apply]
    by_cases hl : l = i m
    · subst hl; simp
    · simp [hl]
  exact ⟨L',hp',hkr,hN'⟩

theorem Data.shift (d : Data s) (hp : d.L.p = 1) (η : ℕ → ℝ)
    (hη : ∀ m, 0 < η m) (hz : Tendsto η atTop (𝓝 0))
    (h : ∀ m, ∃ (A : Finset (Fin (n m))) (v : Fin (n m) → ℝ), IsHalf A v ∧ A.card = 2 ∧
      dot (d.w m - v) (d.w m - v) ≤ η m ^ 2) : Nonempty (PairData d) := by
  choose A v hv ha hr using h
  choose i t u ht hu he using fun m => shift_pair (hv m) (ha m)
  obtain ⟨L',hp',hk,hN⟩ := d.L.flip hp i t ht
  refine ⟨⟨L',fun m => d.w m - Pi.single (i m) (t m : ℝ), hp', ?_, ?_, ?_,
    fun m => 2 * η m, fun m => mul_pos zero_lt_two (hη m), by simpa using hz.const_mul 2, ?_⟩⟩
  · intro m
    rw [d.eq, hk]
    congr 1; abel
  · have hroot := hN.sqrt.mul d.root
    rw [sqrt_one, one_mul] at hroot
    refine hroot.congr' ?_
    filter_upwards [d.L.N_pos] with m hm
    rw [sqrt_div (L'.N_nonneg m), ← mul_assoc, div_mul_cancel₀ _ (sqrt_pos.mpr hm).ne']
  · intro m
    rw [Data.deficit, hp]
    exact Ex_congr fun x => by rw [sd_shift _ _ _ (ht m)]
  · intro m
    refine ⟨rfl,u m,1/2,hu m,by norm_num,by linarith [hη m],?_⟩
    rw [← he, sub_sub_sub_cancel_right, show 2 * η m * (1/2) = η m by ring]
    exact hr m

end Halfspace.Noise.Round
