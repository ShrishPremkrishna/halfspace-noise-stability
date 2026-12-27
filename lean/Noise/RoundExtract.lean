import Noise.RoundShift

/-! Diagonal extraction of a signed pair or a bounded even set of halves. -/
namespace Halfspace.Noise.Round
open Real Filter Finset Topology

variable {n : ℕ → ℕ} {s : EndSeq n}

def Extracted (d : Data s) : Prop :=
  ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ),
    Nonempty (PairData (d.comp φ hφ)) ∨ HalfData (d.comp φ hφ)

theorem Extracted.of_comp {d : Data s} {φ : ℕ → ℕ} {hφ : StrictMono φ}
    (h : Extracted (d.comp φ hφ)) : Extracted d := by
  obtain ⟨ψ,hψ,h⟩ := h
  exact ⟨φ ∘ ψ,hφ.comp hψ,h⟩

theorem Data.direct (d : Data s) (η : ℕ → ℝ) (hη : ∀ m, 0 < η m)
    (hz : Tendsto η atTop (𝓝 0)) (h : ∀ m, CaseI (η m) d.L.p (d.w m)) :
    Nonempty (PairData d) := by
  have hp := (h 0).1
  exact ⟨⟨d.L,d.w,hp,d.eq,d.root,fun m => by rw [Data.deficit,hp],η,hη,hz,
    fun m => hp ▸ h m⟩⟩

theorem Data.halves (d : Data s) (η : ℕ → ℝ) (hz : Tendsto η atTop (𝓝 0))
    (h1 : ∀ m, η m ≤ 1) (h0 : ∀ m, 0 < η m)
    (h : ∀ m, ∃ (A : Finset (Fin (n m))) (v : Fin (n m) → ℝ), IsHalf A v ∧
      Even A.card ∧ 4 ≤ A.card ∧ dot (d.w m - v) (d.w m - v) ≤ η m ^ 2) : HalfData d := by
  choose A v hv he ha hr using h
  obtain ⟨M,hM⟩ := exists_nat_gt (4 * (d.R + 1)^2)
  refine ⟨A,v,M,hv,he,ha,fun m => ?_,?_⟩
  · have hb := sqrt_dot_add_le (d.w m) (v m - d.w m)
    rw [add_sub_cancel, (hv m).dot_self] at hb
    have hc := sqrt_le_sqrt (d.norm m)
    rw [sqrt_sq d.rpos] at hc
    have hd := sqrt_le_sqrt (hr m)
    have heq : dot (d.w m - v m) (d.w m - v m) = dot (v m - d.w m) (v m - d.w m) := by
      rw [dot_sub_self, dot_sub_self, dot_comm (d.w m) (v m)]; ring
    rw [sqrt_sq (h0 m).le, heq] at hd
    have h2 : √((A m).card / (4 : ℝ)) ≤ d.R + 1 := by linarith [h1 m]
    rw [sqrt_le_left (by linarith [d.rpos])] at h2
    exact_mod_cast (show ((A m).card : ℝ) ≤ M by linarith)
  · exact squeeze_zero (fun m => dot_self_nonneg _) hr (by simpa using hz.pow 2)

theorem Data.extract (d : Data s)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ m in atTop, CaseI η d.L.p (d.w m) ∨ CaseII η d.L.p (d.w m)) :
    Extracted d := by
  let η := fun m : ℕ => 1 / ((m : ℝ) + 1)
  have hη (m) : 0 < η m := by unfold η; positivity
  have h1 (m) : η m ≤ 1 := by unfold η; rw [div_le_one (by positivity)]; simp
  have hz : Tendsto η atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨φ,hφ,hcase⟩ := extraction_forall_of_eventually (fun m => h (η m) (hη m))
  let e := d.comp φ hφ
  have hc : ∃ᶠ m in atTop, CaseI (η m) e.L.p (e.w m) ∨ CaseII (η m) e.L.p (e.w m) :=
    (Eventually.of_forall hcase).frequently
  apply Extracted.of_comp (φ := φ) (hφ := hφ)
  rcases frequently_or_distrib.mp hc with hi | hii
  · obtain ⟨ψ,hψ,hpair⟩ := extraction_of_frequently_atTop hi
    exact ⟨ψ,hψ,Or.inl ((e.comp ψ hψ).direct (η ∘ ψ) (fun m => hη _) (hz.comp hψ.tendsto_atTop) hpair)⟩
  have hc' : ∃ᶠ m in atTop,
      (e.L.p = 1 ∧ ∃ A v, IsHalf A v ∧ A.card = 2 ∧ dot (e.w m - v) (e.w m - v) ≤ η m ^ 2) ∨
      (∃ A v, IsHalf A v ∧ Even A.card ∧ 4 ≤ A.card ∧ dot (e.w m - v) (e.w m - v) ≤ η m ^ 2) := by
    refine hii.mono ?_
    rintro m ⟨A,v,hv,he,h2,h4,hr⟩
    by_cases ha : 4 ≤ A.card
    · exact Or.inr ⟨A,v,hv,he,ha,hr⟩
    have hp : e.L.p ≠ 0 := fun h => ha (h4 h)
    obtain ⟨r,hr'⟩ := he
    exact Or.inl ⟨by omega,A,v,hv,by omega,hr⟩
  rcases frequently_or_distrib.mp hc' with hi | hii
  · obtain ⟨ψ,hψ,hpair⟩ := extraction_of_frequently_atTop hi
    exact ⟨ψ,hψ,Or.inl ((e.comp ψ hψ).shift (hpair 0).1 (η ∘ ψ) (fun m => hη _)
      (hz.comp hψ.tendsto_atTop) (fun m => (hpair m).2))⟩
  · obtain ⟨ψ,hψ,hmany⟩ := extraction_of_frequently_atTop hii
    exact ⟨ψ,hψ,Or.inr ((e.comp ψ hψ).halves (η ∘ ψ) (hz.comp hψ.tendsto_atTop)
      (fun m => h1 _) (fun m => hη _) hmany)⟩

end Halfspace.Noise.Round
