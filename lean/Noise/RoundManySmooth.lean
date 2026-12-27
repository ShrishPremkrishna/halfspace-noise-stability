import Noise.RoundManyTie
import Half.CaseI

/-! Summation of a reference residual, and stability of its smooth part
under a perturbation tending to zero in Euclidean norm. -/

namespace Halfspace.Noise.Round.Many
open Real Filter Finset Topology
noncomputable section

variable {n : ℕ → ℕ} {s : EndSeq n} (q : EndCut) (d : Data s)
  {v w z : ∀ m, Fin (n m) → ℝ} {B B' : ℝ}

lemma res_dom (L : WeakLat n) (hz : ∀ m, dot (z m) (z m) ≤ 1)
    (hv : ∀ᶠ m in atTop, dot (v m) (v m) ≤ B) :
    Dominated L fun m j x => lin (z m) x * D₀ q (d.scaleR m) (j + lin (v m) x) := by
  obtain ⟨C,hC,h⟩ := uniform_scale (decay_res q) (half_pos d.lpos)
  refine ⟨_, (major_prod L hz hv).mul (show 0 < C*2 by positivity), ?_⟩
  filter_upwards [d.r_bounds] with m hm j x
  have hh := shift_weight (h _ hm.1) j (lin (v m) x)
  rw [residual, sign_smul (d.r_pos m)] at hh
  rw [abs_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hh (abs_nonneg _)).trans_eq (by ring)

lemma sign_weight (j y : ℝ) :
    |Real.sign (j+y) - Real.sign j| * (1+j^2) ≤ 2 * (1+y^2) := by
  rcases le_or_gt |j| |y| with h | h
  · have hs : |Real.sign (j+y) - Real.sign j| ≤ 2 :=
      (abs_sub _ _).trans (by linarith [abs_sign_le (j+y), abs_sign_le j])
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, sq_abs] at h2
    gcongr
  have he : Real.sign (j+y) = Real.sign j := by
    rcases lt_or_ge j 0 with hj | hj
    · rw [abs_of_neg hj] at h
      rw [Real.sign_of_neg (by linarith [le_abs_self y]), Real.sign_of_neg hj]
    · rw [abs_of_nonneg hj] at h
      rw [Real.sign_of_pos (by linarith [neg_le_abs y]), Real.sign_of_pos (by linarith [abs_nonneg y])]
  rw [he, sub_self, abs_zero, zero_mul]; positivity

lemma sign_dom (L : WeakLat n) (hz : ∀ m, dot (z m) (z m) ≤ 1)
    (hv : ∀ᶠ m in atTop, dot (v m) (v m) ≤ B) :
    Dominated L fun m j x => lin (z m) x * (Real.sign (j + lin (v m) x) - Real.sign j) := by
  refine ⟨_, (major_prod L hz hv).mul zero_lt_two, Eventually.of_forall fun m j x => ?_⟩
  rw [abs_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (sign_weight _ _) (abs_nonneg _)).trans_eq (by ring)

def baseTest (v z : ∀ m, Fin (n m) → ℝ) (m : ℕ) (j : ℤ) (x : Cube (n m)) :=
  lin (z m) x * D₀ q (d.scaleR m) (j + lin (v m) x) -
    lin (z m) x * (Real.sign (j + lin (v m) x) - Real.sign j)

lemma smooth_diff (L : WeakLat n) (hz : ∀ m, dot (z m) (z m) ≤ 1)
    (hv : ∀ᶠ m in atTop, dot (v m) (v m) ≤ B)
    (hw : ∀ᶠ m in atTop, dot (w m) (w m) ≤ B')
    (h : Tendsto (fun m => dot (w m - v m) (w m - v m)) atTop (𝓝 0)) :
    Tendsto (fun m => √(L.N m) * Ex (fun x => lin (z m) x *
      (q.g (d.scaleR m * lin (L.kr m + v m) x) -
       q.g (d.scaleR m * lin (L.kr m + w m) x)))) atTop (𝓝 0) := by
  have hd : Dominated L fun m j x => baseTest q d w z m j x - baseTest q d v z m j x :=
    ((res_dom q d L hz hw).sub (sign_dom L hz hw)).sub
      ((res_dom q d L hz hv).sub (sign_dom L hz hv))
  have eq (m) (j : ℤ) (x) : baseTest q d w z m j x - baseTest q d v z m j x =
      lin (z m) x * (q.g (d.scaleR m * (j + lin (v m) x)) -
        q.g (d.scaleR m * (j + lin (w m) x))) := by
    unfold baseTest D₀; ring
  refine hd.negligible _ (Eventually.of_forall fun m x j hj => ?_) fun j _ => ?_
  · rw [eq, lin_add, lin_add, hj]
  obtain ⟨K,hK,hg⟩ := q.lip
  let e := fun m => w m - v m
  let c := fun m => K * 2 * √(dot (e m) (e m))
  have hc : Tendsto c atTop (𝓝 0) := by simpa using h.sqrt.const_mul (K*2)
  obtain ⟨C,_,hC⟩ := major_prod L hz (Eventually.of_forall fun m => hat_self_le (e m))
  refine squeeze_zero_norm' ?_ (show Tendsto (fun m => c m * C) atTop (𝓝 0) by
    simpa using hc.mul_const C)
  filter_upwards [hC,d.r_bounds] with m hm hr
  rw [norm_eq_abs]
  have hcm : 0 ≤ c m := by unfold c; positivity
  have hle (x) : |baseTest q d w z m j x - baseTest q d v z m j x| ≤
      c m * (|lin (z m) x| * (1 + lin (hat (e m)) x ^ 2)) := by
    rw [eq, abs_mul, abs_sub_comm]
    refine (mul_le_mul_of_nonneg_left (hg _ _) (abs_nonneg _)).trans ?_
    rw [← mul_sub, add_sub_add_left_eq_sub, ← lin_sub, abs_mul,
      abs_of_pos (d.r_pos m), lin_hat (e m), abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    have hy : |lin (hat (e m)) x| ≤ 1 + lin (hat (e m)) x ^ 2 := by
      nlinarith [sq_nonneg (|lin (hat (e m)) x| - 1), sq_abs (lin (hat (e m)) x)]
    unfold c
    rw [show ∀ a b t : ℝ, K * 2 * a * (b * (1+t^2)) =
        b * (K * (2 * (a * (1+t^2)))) by intros; ring]
    gcongr
    exact hr.2
  have hs := L.onSlice_le m j hle
  rw [WeakLat.onSlice_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (hm.2 j) hcm)

variable {a : ∀ m, Finset (Fin (n m))} {M : ℕ}

lemma ref_sum (L : WeakLat n) (hz : ∀ m, dot (z m) (z m) ≤ 1)
    (ho : Tendsto (fun m => dot (z m) (L.kr m) / √(L.N m)) atTop (𝓝 0))
    (hM : ∀ m, (a m).card ≤ M) (hv : ∀ᶠ m in atTop, dot (v m) (v m) ≤ B)
    (hs : ∀ m i, i ∉ a m → v m i = 0) (g : ∀ m, Cube (n m) → ℝ)
    (hg : ∀ᶠ m in atTop, ∀ x, HasSum
      (fun l => D₀ q (d.scaleR m) (J L.p l + lin (v m) x)) (g m x)) :
    Tendsto (fun m => √(L.N m) * Ex (fun x =>
      lin (z m) x * D₀ q (d.scaleR m) (lin (L.kr m + v m) x)) -
      k0 * Ex (fun x => lin (z m) x * g m x)) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := decay_res q
  let F := fun m (j : ℤ) x => D₀ q (d.scaleR m) (j + lin (v m) x)
  have hF (m j x) : |F m j x| ≤ C := by
    have h := hc (d.scaleR m * (j + lin (v m) x))
    rw [residual, sign_smul (d.r_pos m)] at h
    exact (le_mul_of_one_le_right (abs_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))).trans h
  have hm := match_dep L hM (good_id L z hz ho hM) F hF
    (fun m j x y h => by unfold F; rw [lin_dep (hs m) h])
  refine (res_dom q d L hz hv).sum hm _ _ (Eventually.of_forall fun m x j hj => ?_) ?_
  · rw [lin_add, hj]
  exact hg.mono fun _ hm x => (hm x).mul_left _

lemma ref_zero (hv : ∀ m, IsHalf (a m) (v m)) (he : ∀ m, Even (a m).card)
    (hM : ∀ m, (a m).card ≤ M) (hz : ∀ m, dot (z m) (z m) ≤ 1)
    (ho : Tendsto (fun m => dot (z m) (d.L.kr m) / √(d.L.N m)) atTop (𝓝 0))
    (h : Tendsto (fun m => dot (d.w m - v m) (d.w m - v m)) atTop (𝓝 0)) :
    Tendsto (fun m => √(d.L.N m) * Ex (fun x => lin (z m) x *
      (Real.sign (lin (d.L.kr m + v m) x) - s.smooth q m x))) atTop (𝓝 0) := by
  have hb := Eventually.of_forall (f := atTop) (half_bound hv hM)
  have h₁ := ref_sum q d d.L hz ho hM hb (fun m => (hv m).2) (fun _ _ => 0)
    (Eventually.of_forall fun m x => by
      obtain ⟨_,_,hval⟩ := half_vals (hv m) (he m) d.L.p
      obtain ⟨y,hy,_,_⟩ := hval x
      rw [hy]; exact midpoint q (d.r_pos m) _ _)
  simp only [mul_zero, Ex_const, sub_zero] at h₁
  have h₂ := smooth_diff q d d.L hz hb (Eventually.of_forall d.norm) h
  rw [← add_zero (0 : ℝ)]
  refine (h₁.add h₂).congr fun m => ?_
  rw [← mul_add, ← Ex_add]
  refine congrArg _ (Ex_congr fun x => ?_)
  rw [EndSeq.smooth, d.S_eq, lin_add (d.L.kr m) (d.w m), D₀, Data.scaleR, div_mul_eq_mul_div, div_mul_eq_mul_div]
  ring

end
end Halfspace.Noise.Round.Many
