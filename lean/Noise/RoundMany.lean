import Noise.RoundManySmooth

/-! Four or more half entries. Removing the component of the error along
the unit normal gives an exactly perpendicular test. This only changes
the scaling of the original sign. -/

namespace Halfspace.Noise.Round
open Real Filter Finset Topology
noncomputable section

namespace Many

variable {n : ℕ → ℕ} {s : EndSeq n} (d : Data s)
  {a : ∀ m, Finset (Fin (n m))} {v z : ∀ m, Fin (n m) → ℝ} {M : ℕ}

lemma perp_kr (hz : ∀ m, dot (z m) (z m) ≤ 1) (ho : ∀ m, dot (z m) (s.a m) = 0) :
    Tendsto (fun m => dot (z m) (d.L.kr m) / √(d.L.N m)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun m => ?_) (d.L.sqrtN_top.const_div_atTop d.R)
  have he := ho m
  rw [d.eq m, dot_smul_right, dot_add_right, mul_eq_zero] at he
  rw [norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _),
    eq_neg_of_add_eq_zero_left (he.resolve_left (d.pos m).ne'), abs_neg]
  refine div_le_div_of_nonneg_right ((abs_dot_le _ _).trans ?_) (sqrt_nonneg _)
  have h₁ : √(dot (z m) (z m)) ≤ 1 := by simpa using sqrt_le_sqrt (hz m)
  have h₂ := sqrt_le_sqrt (d.norm m)
  rw [sqrt_sq d.rpos] at h₂
  exact (mul_le_of_le_one_left (sqrt_nonneg _) h₁).trans h₂

lemma choose_test (ht : ∀ᶠ m in atTop, ∃ x, lin (d.L.kr m + v m) x = 0)
    (h : Tendsto (fun m => dot (d.w m - v m) (d.w m - v m)) atTop (𝓝 0)) :
    ∃ z : ∀ m, Fin (n m) → ℝ, (∀ m, dot (z m) (z m) ≤ 1) ∧
      (∀ m, dot (z m) (s.a m) = 0) ∧
      ∀ᶠ m in atTop, dot (z m) (z m) = 1 ∧ ∀ x,
        Real.sign (lin (d.L.kr m + v m) x) * lin (z m) x +
          |lin (z m) x| * tie (lin (d.L.kr m + v m) x) ≤ s.f m x * lin (z m) x := by
  let e := fun m => d.w m - v m
  let c := fun m => dot (e m) (s.a m)
  let b := fun m => e m - c m • s.a m
  have hunit (m) : dot (s.a m) (s.a m) = 1 := by rw [dot_self_eq, s.unit]
  have hc : Tendsto c atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (show Tendsto (fun m => √(dot (e m) (e m)))
      atTop (𝓝 0) by simpa using h.sqrt)
    rw [norm_eq_abs]
    simpa only [hunit, sqrt_one, mul_one] using abs_dot_le (e m) (s.a m)
  refine ⟨fun m => hat (b m), fun m => hat_self_le _, fun m => ?_, ?_⟩
  · rw [hat_dot, show dot (b m) (s.a m) = 0 by
      unfold b c; rw [dot_sub_left, dot_smul_left, hunit, mul_one, sub_self], mul_zero]
  filter_upwards [ht, (hc.mul d.zero).eventually_lt_const (show (0 : ℝ)*0 < 1 by norm_num)]
    with m ht hm
  have hp : 0 < 1 - c m * d.ρ m := sub_pos.mpr hm
  have he (x) : lin (d.L.kr m + v m + b m) x =
      (1 - c m * d.ρ m) * (lin (d.L.kr m) x + lin (d.w m) x) := by
    unfold b e
    rw [lin_add, lin_add, lin_sub, lin_sub, lin_smul, d.eq m, lin_smul, lin_add]
    ring
  have hn (x) : lin (d.L.kr m + v m + b m) x ≠ 0 := by
    have hs := s.strict m x
    rw [d.eq m, lin_smul, lin_add] at hs
    rw [he]
    exact mul_ne_zero hp.ne' (right_ne_zero_of_mul hs)
  have hb : b m ≠ 0 := by
    obtain ⟨x,hx⟩ := ht
    intro h0
    exact hn x (by rw [h0, add_zero, hx])
  refine ⟨hat_self hb,fun x => ?_⟩
  have hi := tie_hat (d.L.kr m + v m) hb x (hn x)
  rw [he, sign_smul hp] at hi
  rw [EndSeq.f, d.S_eq, sign_smul (d.pos m)]
  exact hi

lemma test_lower (q : EndCut) (hv : ∀ m, IsHalf (a m) (v m)) (he : ∀ m, Even (a m).card)
    (ha : ∀ m, 4 ≤ (a m).card) (hM : ∀ m, (a m).card ≤ M)
    (h : Tendsto (fun m => dot (d.w m - v m) (d.w m - v m)) atTop (𝓝 0)) :
    ∃ z, s.Test z ∧ ∀ᶠ m in atTop, 1/20 ≤ d.pr q z m := by
  obtain ⟨z,hz,ho,hi⟩ := choose_test d (ties_exist d.L hv he ha hM) h
  have htest : s.Test z := by
    refine ⟨tendsto_const_nhds.congr' (hi.mono fun _ hm => hm.1.symm),
      tendsto_const_nhds.congr fun m => (ho m).symm⟩
  have hk := perp_kr d hz ho
  have h₁ := ref_zero q d hv he hM hz hk h
  have h₂ := tie_limit hv he hM (good_abs d.L z hz hk hM) (by
    simp only [abs_abs]
    exact major_prod d.L hz (Eventually.of_forall (half_bound hv hM)))
  have hκ := k0_pos
  have hε : -k0 / 20 < 0 := by linarith
  refine ⟨z,htest,?_⟩
  filter_upwards [hi, h₁.eventually (le_mem_nhds hε), h₂.eventually (le_mem_nhds hε),
    d.root.eventually_le_const (show (1 : ℝ) < 2 by norm_num)] with m hm h1 h2 hr
  have h3 := mul_le_mul_of_nonneg_left (parity_lower d.L.p (hv m) (he m) (ha m) hm.1) hκ.le
  have h4 : Ex (fun x => lin (z m) x * (Real.sign (lin (d.L.kr m + v m) x) -
      s.smooth q m x)) + Ex (fun x => |lin (z m) x| * tie (lin (d.L.kr m + v m) x))
      ≤ s.proj q z m := by
    rw [← Ex_add]
    refine Ex_mono fun x => ?_
    unfold EndSeq.res
    linarith only [hm.2 x]
  have h5 : k0 / 10 ≤ √(d.L.N m) * s.proj q z m := by
    linarith only [h1,h2,h3,mul_le_mul_of_nonneg_left h4 (sqrt_nonneg (d.L.N m))]
  have hp : 0 < √(d.L.N m) := lt_of_le_of_ne (sqrt_nonneg _) fun h0 => by
    rw [← h0, zero_mul] at h5; linarith
  rw [Data.pr, le_div_iff₀ (mul_pos hκ (d.pos m))]
  apply le_of_mul_le_mul_left _ hp
  linarith only [mul_le_mul_of_nonneg_left hr hκ.le,h5]

end Many

/-- Four or more signed halves always leave a strictly positive projection
on the direction that breaks the ties. -/
theorem many_halves : ManyHalves := by
  intro q hq n s d a v M hv he ha hM h
  obtain ⟨z,hz,hp⟩ := Many.test_lower d q hv he ha hM h
  have hε : (0 : ℝ) < 1/1000 := by norm_num
  obtain ⟨m,hm,h₁,h₂⟩ := (hp.and ((d.one_test hq hz hε).and
    (h.eventually_le_const hε))).exists
  have h₃ : d.deficit m ≤ 1/2 + dot (d.w m - v m) (d.w m - v m) :=
    Many.deficit_upper d.L.p (hv m) (he m) (ha m) _
  linarith only [h₁,h₂,h₃,pow_le_pow_left₀ (by norm_num) hm 2]

/-- info: 'Halfspace.Noise.Round.many_halves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms many_halves

end
end Halfspace.Noise.Round
