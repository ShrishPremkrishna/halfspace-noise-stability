import Noise.NearWalsh
import Noise.EndLoss

/-! Splitting off a bounded head. NearOne.md, section 2 and the choice of the head. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def onHead (H : Finset (Fin n)) (a : Fin n → ℝ) (i : Fin n) := if i ∈ H then a i else 0
def offHead (H : Finset (Fin n)) (a : Fin n → ℝ) (i : Fin n) := if i ∈ H then 0 else a i

theorem head_add (H : Finset (Fin n)) (a : Fin n → ℝ) : onHead H a + offHead H a = a := by
  funext i; by_cases h : i ∈ H <;> simp [onHead, offHead, h]

def headMix (H : Finset (Fin n)) (x y : Cube n) (i : Fin n) := if i ∈ H then y i else x i

theorem lin_mix_on (H : Finset (Fin n)) (a : Fin n → ℝ) (x y : Cube n) :
    lin (onHead H a) (headMix H x y) = lin (onHead H a) y :=
  sum_congr rfl fun i _ => by by_cases h : i ∈ H <;> simp [onHead, headMix, h]

theorem lin_mix_off (H : Finset (Fin n)) (a : Fin n → ℝ) (x y : Cube n) :
    lin (offHead H a) (headMix H x y) = lin (offHead H a) x :=
  sum_congr rfl fun i _ => by by_cases h : i ∈ H <;> simp [offHead, headMix, h]

def mixEquiv (H : Finset (Fin n)) : Cube n × Cube n ≃ Cube n × Cube n where
  toFun p := (headMix H p.1 p.2, headMix H p.2 p.1)
  invFun p := (headMix H p.1 p.2, headMix H p.2 p.1)
  left_inv p := by ext i <;> by_cases h : i ∈ H <;> simp [headMix, h]
  right_inv p := by ext i <;> by_cases h : i ∈ H <;> simp [headMix, h]

/-- The coordinates in H and those outside are independent. -/
theorem mix_mean (H : Finset (Fin n)) (F : Cube n → ℝ) :
    Ex (fun y => Ex fun x => F (headMix H x y)) = Ex F := by
  have h := (mixEquiv H).sum_comp (fun p => F p.1)
  change ∑ p : Cube n × Cube n, F (headMix H p.1 p.2) = _ at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right, sum_comm] at h
  simp only [Ex, ← sum_div]
  rw [h]
  dsimp only
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  push_cast
  field_simp

/-- Correlation of the sign of an affine form with a linear form. -/
def restCorr (t v : Fin n → ℝ) (c : ℝ) := Ex fun x => Real.sign (c + lin t x) * lin v x

theorem dot_offHead_le (H : Finset (Fin n)) (a : Fin n → ℝ) :
    dot (offHead H a) (offHead H a) ≤ dot a a :=
  sum_le_sum fun i _ => by
    unfold offHead; split_ifs
    · rw [zero_mul]; exact mul_self_nonneg _
    · exact le_rfl

/-- (2.1): a head costs at most its size times d. -/
theorem head_bound (H : Finset (Fin n)) (a q : Fin n → ℝ) {d : ℝ} (hq : ∀ i, |q i| ≤ d) :
    dot (affineChow a 0) q ≤ H.card * d +
      Ex (fun y => restCorr (offHead H a) (offHead H q) (lin (onHead H a) y)) := by
  have hc (i : Fin n) : |affineChow a 0 i| ≤ 1 := by
    refine (abs_Ex_le _).trans ((Ex_mono fun x => ?_).trans_eq (Ex_const (n := n) (r := 1)))
    rw [abs_mul, abs_sg, mul_one]; exact abs_sign_le _
  have h1 : dot (affineChow a 0) (onHead H q) ≤ H.card * d := by
    calc
      _ = ∑ i ∈ H, affineChow a 0 i * q i := by simp [dot, onHead]
      _ ≤ ∑ _i ∈ H, d := sum_le_sum fun i _ => (le_abs_self _).trans (by
        rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans (hq i))
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have h2 : dot (affineChow a 0) (offHead H q) =
      Ex (fun y => restCorr (offHead H a) (offHead H q) (lin (onHead H a) y)) := by
    rw [dot_comm]
    unfold affineChow
    rw [← Ex_mul_lin, ← mix_mean H]
    refine Ex_congr fun y => Ex_congr fun x => ?_
    conv_lhs => lhs; rw [← head_add H a]
    rw [lin_add, lin_mix_on, lin_mix_off, lin_mix_off, sub_zero]
  conv_lhs => rw [← head_add H q]
  rw [dot_add_right, h2]
  linarith

theorem sign_shift_sq {c u w : ℝ} (hw : 0 < w) (h : w < |c|) :
    (Real.sign (c + u) - Real.sign c) ^ 2 ≤ (2 / w) ^ 2 * u ^ 2 := by
  by_cases hu : |u| < |c|
  · have e : Real.sign (c + u) = Real.sign c := by
      rcases lt_trichotomy c 0 with h0 | h0 | h0
      · rw [abs_of_neg h0] at hu
        rw [Real.sign_of_neg h0, Real.sign_of_neg (by linarith [(abs_lt.mp hu).2])]
      · rw [h0, abs_zero] at h; linarith
      · rw [abs_of_pos h0] at hu
        rw [Real.sign_of_pos h0, Real.sign_of_pos (by linarith [(abs_lt.mp hu).1])]
    rw [e, sub_self, zero_pow two_ne_zero]; positivity
  · have h1 : (Real.sign (c + u) - Real.sign c) ^ 2 ≤ 4 := by
      have := abs_le.mp (abs_sign_le (c + u))
      have := abs_le.mp (abs_sign_le c)
      nlinarith
    have h2 : w ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ hw.le (h.le.trans (not_lt.mp hu)) 2
    refine h1.trans ?_
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    linarith

/-- (2.2): outside a window the head decides. -/
theorem rest_window (t v : Fin n → ℝ) (hv : dot v v ≤ 1) (c : ℝ) {w : ℝ} (hw : 0 < w) :
    restCorr t v c ≤ (if |c| ≤ w then 1 else 0) + 2 / w * √(dot t t) := by
  have ht := sqrt_nonneg (dot t t)
  split_ifs with h
  · have h1 : restCorr t v c ≤ 1 := by
      calc
        _ ≤ Ex fun x => |lin v x| := Ex_mono fun x => (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _))
        _ ≤ √(dot v v) := Ex_abs_le v
        _ ≤ 1 := (sqrt_le_sqrt hv).trans_eq sqrt_one
    linarith [show 0 ≤ 2 / w * √(dot t t) by positivity]
  · rw [zero_add]
    have e : restCorr t v c = Ex fun x => (Real.sign (c + lin t x) - Real.sign c) * lin v x := by
      simp only [sub_mul, Ex_sub, Ex_mul_left]
      have h0 : Ex (lin v) = 0 := by
        have := Ex_equiv (flipBits fun _ => true) (lin v)
        have h1 (x : Cube n) : lin v (flipBits (fun _ => true) x) = -lin v x := by
          rw [lin_flipBits, show maskVec v (fun _ => true) = v by funext i; simp [maskVec]]; ring
        simp only [h1, Ex_neg] at this
        linarith [show Ex (fun x => lin v x) = Ex (lin v) from rfl]
      rw [show Ex (fun x => lin v x) = 0 from h0, mul_zero, sub_zero, restCorr]
    rw [e]
    refine le_of_sq_le_sq ((Ex_cs _ _).trans ?_) (by positivity)
    rw [Ex_sq, mul_pow, sq_sqrt (dot_self_nonneg t)]
    calc
      _ ≤ Ex (fun x => (Real.sign (c + lin t x) - Real.sign c) ^ 2) * 1 :=
        mul_le_mul_of_nonneg_left hv (Ex_nonneg fun x => sq_nonneg _)
      _ ≤ Ex (fun x => (2 / w) ^ 2 * lin t x ^ 2) := by
        rw [mul_one]; exact Ex_mono fun x => sign_shift_sq hw (not_le.mp h)
      _ = _ := by rw [Ex_mul_left, Ex_sq]

/-- (2.4): a regular rest behaves as a Gaussian. -/
theorem rest_regular (H : Finset (Fin n)) (a : Fin n → ℝ) {d : ℝ} (hd : 0 < d)
    (hd' : d ^ 2 ≤ 1 / 4) {τ : ℝ} (hτ : 0 < τ) (hτ' : τ ≤ 1 / 2)
    (hT : 0 < √(dot (offHead H a) (offHead H a)))
    (hr : ∀ i, |offHead H a i| ≤ τ * √(dot (offHead H a) (offHead H a))) (c : ℝ) :
    restCorr (offHead H a) (offHead H (maskDir a d)) c ≤
      radialSlope (c / √(dot (offHead H a) (offHead H a))) * (k0 * (1 + 2 * d ^ 2)) +
        4200 * τ := by
  have hd1 : d ^ 2 ≤ 1 := by linarith
  set t := offHead H a with ht
  set v := offHead H (maskDir a d) with hv
  set S := √(dot t t) with hS
  have hn : t ≠ 0 := by
    intro h
    rw [hS, h, dot_zero_left, sqrt_zero] at hT
    exact lt_irrefl _ hT
  have hu : ∑ i, hat t i ^ 2 = 1 := (dot_self_eq _).symm.trans (hat_self hn)
  have hl (i : Fin n) : |hat t i| ≤ τ := by
    rw [hat, Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hT, inv_mul_le_iff₀ hT,
      mul_comm]
    exact hr i
  have e : restCorr t v c = dot v (affineChow (hat t) (-(c / S))) := by
    unfold affineChow restCorr
    rw [← Ex_mul_lin]
    refine Ex_congr fun x => ?_
    rw [← sign_smul hT (lin (hat t) x - -(c / S)), lin_hat]
    congr 2; field_simp; ring
  have h1 := affine_chow_bound (hat t) (-(c / S)) hu hτ hτ' hl
  have hvn : dot v v ≤ 1 := (dot_offHead_le H _).trans (maskDir_norm a hd hd1)
  set z := affineChow (hat t) (-(c / S)) - radialSlope (-(c / S)) • hat t with hz
  have h2 : dot v z ≤ 4200 * τ := by
    refine (le_abs_self _).trans ((abs_dot_le v z).trans ?_)
    calc
      _ ≤ 1 * √(dot z z) := mul_le_mul_of_nonneg_right ((sqrt_le_sqrt hvn).trans_eq sqrt_one) (sqrt_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact h1
  have h3 : dot v (hat t) = dot (hat t) (maskDir a d) := by
    rw [dot_comm]
    refine sum_congr rfl fun i _ => ?_
    by_cases h : i ∈ H <;> simp [hv, ht, hat, offHead, h]
  have h4 : dot v (hat t) ≤ k0 * (1 + 2 * d ^ 2) := by
    rw [h3]
    have := sparse_loss (hat t) hu hd hd'
    linarith [maskDir_test a (hat t) hd hd1, mul_pos endSaving_pos (endLoss_pos hu hd)]
  rw [hz, dot_sub_right, dot_smul_right,
    show radialSlope (-(c / S)) = radialSlope (c / S) by simp [radialSlope]] at h2
  rw [e]
  linarith [mul_le_mul_of_nonneg_left h4 (radialSlope_bounds (c / S)).1.le]

theorem pair_mean (i : Fin n) (F : Cube n → ℝ) {B : ℝ} (h : ∀ x, F x + F (fl i x) ≤ 2 * B) :
    Ex F ≤ B := by
  have h1 := Ex_mono h
  rw [Ex_add, Ex_equiv (fl i) F, Ex_const] at h1
  linarith [show Ex (fun x => F x) = Ex F from rfl]

theorem pair_far (h : Fin n → ℝ) (i : Fin n) (x : Cube n) :
    |h i| ≤ |lin h x| ∨ |h i| ≤ |lin h (fl i x)| := by
  rw [lin_fl]
  by_contra! hc
  have h1 := abs_sub (lin h x) (lin h x - 2 * (h i * sg (x i)))
  rw [sub_sub_cancel, abs_mul, abs_mul, abs_sg, mul_one, abs_two] at h1
  linarith [hc.1, hc.2]

theorem window_half (h : Fin n → ℝ) (i : Fin n) {w : ℝ} (hw : w < |h i|) :
    Ex (fun x => if |lin h x| ≤ w then (1 : ℝ) else 0) ≤ 1 / 2 := by
  refine pair_mean i _ fun x => ?_
  rcases pair_far h i x with k | k <;> simp only [not_le.mpr (hw.trans_le k), ite_false] <;>
    split_ifs <;> norm_num

theorem slope_mean (h : Fin n → ℝ) (i : Fin n) {w S : ℝ} (hw : 0 < w) (hwi : w < |h i|)
    (hS : 0 < S) (hS' : S ≤ 1) :
    Ex (fun x => radialSlope (lin h x / S)) ≤ k0 * ((1 + exp (-w ^ 2 / 2)) / 2) := by
  have h1 (y : ℝ) : radialSlope (y / S) ≤ k0 := by
    unfold radialSlope
    exact mul_le_of_le_one_right k0_pos.le (exp_le_one_iff.mpr (by nlinarith [sq_nonneg (y / S)]))
  have h2 (y : ℝ) (hy : |h i| ≤ |y|) : radialSlope (y / S) ≤ k0 * exp (-w ^ 2 / 2) := by
    unfold radialSlope
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) k0_pos.le
    have h3 : w ≤ |y / S| := by
      rw [abs_div, abs_of_pos hS, le_div_iff₀ hS]
      nlinarith
    have h4 := pow_le_pow_left₀ hw.le h3 2
    rw [sq_abs] at h4
    linarith
  refine pair_mean i _ fun x => ?_
  rcases pair_far h i x with k | k
  · linarith [h2 _ k, h1 (lin h (fl i x))]
  · linarith [h2 _ k, h1 (lin h x)]

/-- After k steps the rest is regular or geometrically small. -/
theorem choose_head (a : Fin n → ℝ) (ha : ∑ i, a i ^ 2 = 1) (i₀ : Fin n) {τ : ℝ} (hτ : 0 < τ)
    (hτ' : τ ≤ 1 / 2) (k : ℕ) :
    ∃ H : Finset (Fin n), i₀ ∈ H ∧ H.card ≤ k + 1 ∧
      ((0 < √(dot (offHead H a) (offHead H a)) ∧
        ∀ i, |offHead H a i| ≤ τ * √(dot (offHead H a) (offHead H a))) ∨
      dot (offHead H a) (offHead H a) ≤ (1 - τ ^ 2) ^ k) := by
  have hp : 0 < 1 - τ ^ 2 := by nlinarith
  induction k with
  | zero =>
    refine ⟨{i₀}, mem_singleton_self _, by simp, Or.inr ?_⟩
    rw [pow_zero, ← ha, ← dot_self_eq]
    exact dot_offHead_le _ _
  | succ k ih =>
    obtain ⟨H, h0, hc, h | h⟩ := ih
    · exact ⟨H, h0, by omega, Or.inl h⟩
    by_cases hT : 0 < √(dot (offHead H a) (offHead H a))
    · by_cases hr : ∀ i, |offHead H a i| ≤ τ * √(dot (offHead H a) (offHead H a))
      · exact ⟨H, h0, by omega, Or.inl ⟨hT, hr⟩⟩
      push Not at hr
      obtain ⟨i, hi⟩ := hr
      have hiH : i ∉ H := by
        intro h
        simp only [offHead, h, ite_true, abs_zero] at hi
        exact absurd hi (not_lt.mpr (by positivity))
      refine ⟨insert i H, mem_insert_of_mem h0, by rw [card_insert_of_notMem hiH]; omega,
        Or.inr ?_⟩
      have e : dot (offHead (insert i H) a) (offHead (insert i H) a) =
          dot (offHead H a) (offHead H a) - offHead H a i ^ 2 := by
        have h3 (j : Fin n) : offHead (insert i H) a j * offHead (insert i H) a j =
            offHead H a j * offHead H a j - if j = i then offHead H a i ^ 2 else 0 := by
          by_cases h : j = i
          · subst h; simp [offHead, hiH, sq]
          · simp [offHead, mem_insert, h]
        simp only [dot, h3, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
      have h2 := pow_le_pow_left₀ (by positivity) hi.le 2
      rw [mul_pow, sq_sqrt (dot_self_nonneg _), sq_abs] at h2
      rw [e, pow_succ (1 - τ ^ 2) k]
      nlinarith [mul_le_mul_of_nonneg_right h hp.le]
    · have h2 : dot (offHead H a) (offHead H a) = 0 :=
        le_antisymm (sqrt_eq_zero'.mp (le_antisymm (not_lt.mp hT) (sqrt_nonneg _)))
          (dot_self_nonneg _)
      exact ⟨H, h0, by omega, Or.inr (by rw [h2]; positivity)⟩

end
end Halfspace.Noise
