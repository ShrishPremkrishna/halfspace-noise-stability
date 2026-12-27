import Noise.EndFlip
import Noise.EndAffine

/-! The averaged mask sign has singleton coefficients at most d², and almost all of its
correlation with a Boolean function sits on them. NearOne.md, (1.2). -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

theorem T_one (f : Cube n → ℝ) (x : Cube n) : T 1 f x = f x := by
  rw [T_eq_flipLaw, sum_eq_single x]
  · simp [flipLaw]
  · intro y _ hy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    rw [flipLaw, prod_eq_zero (mem_univ i), zero_mul]
    rw [ite_eq_right (Ne.symm hi)]; norm_num
  · simp

theorem parseval (f g : Cube n → ℝ) :
    Ex (fun x => f x * g x) = ∑ A : Finset (Fin n), coeff f A * coeff g A := by
  rw [← Ex_congr fun x => congrArg (f x * ·) (T_one g x)]
  simp only [T_expand, one_pow, one_mul, mul_sum]
  rw [Ex_sum univ (fun A x => f x * (walsh A x * coeff g A))]
  refine sum_congr rfl fun A _ => ?_
  conv_rhs => lhs; unfold coeff
  rw [← Ex_mul_right]
  exact Ex_congr fun x => by ring

theorem coeff_single (f : Cube n → ℝ) (i : Fin n) :
    coeff f {i} = Ex fun x => f x * sg (x i) := by simp [coeff, walsh]

theorem walsh_fl {A : Finset (Fin n)} {i : Fin n} (hi : i ∈ A) (x : Cube n) :
    walsh A (fl i x) = -walsh A x := by
  rw [walsh, walsh, ← mul_prod_erase A _ hi, ← mul_prod_erase A _ hi, sg_fl, ite_eq_left rfl, neg_mul]
  congr 2
  exact prod_congr rfl fun j hj => by rw [sg_fl, ite_eq_right (ne_of_mem_erase hj)]

theorem coeff_mask_zero (a : Fin n → ℝ) (I : Cube n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∈ A) (h : I i = false) : coeff (maskSign a I) A = 0 := by
  have e := Ex_equiv (fl i) (fun x => maskSign a I x * walsh A x)
  have hm : maskVec a I i = 0 := by simp [maskVec, h]
  simp only [walsh_fl hi, maskSign, lin_fl, hm, zero_mul, mul_zero, sub_zero, mul_neg, Ex_neg] at e
  change Ex (fun x => Real.sign (lin (maskVec a I) x) * walsh A x) = 0
  linarith

theorem coeff_mask_empty (a : Fin n → ℝ) (I : Cube n) : coeff (maskSign a I) ∅ = 0 := by
  have e := Ex_equiv (flipBits I) (maskSign a I)
  simp only [maskSign_flip, Ex_neg] at e
  simp only [coeff, walsh, prod_empty, mul_one]
  change Ex (fun x => maskSign a I x) = 0
  linarith [show Ex (fun x => maskSign a I x) = Ex (maskSign a I) from rfl]

theorem coeff_mean (a : Fin n → ℝ) (d : ℝ) (A : Finset (Fin n)) :
    coeff (meanSign a d) A = ∑ I, maskWeight d I * coeff (maskSign a I) A := by
  simp only [coeff, meanSign, sum_mul, ← Ex_mul_left]
  rw [Ex_sum]
  exact sum_congr rfl fun I _ => Ex_congr fun x => by ring

theorem mask_contains (d : ℝ) (A : Finset (Fin n)) :
    ∑ I : Cube n, maskWeight d I * (if ∀ i ∈ A, I i = true then 1 else 0) = (d ^ 2) ^ A.card := by
  have h := maskWeight_prod d (fun (i : Fin n) b => if i ∈ A then (if b then (1 : ℝ) else 0) else 1)
  have e (I : Cube n) : (∏ i, if i ∈ A then (if I i then (1 : ℝ) else 0) else 1) =
      if ∀ i ∈ A, I i = true then 1 else 0 := by
    rw [prod_ite_mem, univ_inter, prod_ite_zero]
    simp
  simp only [e] at h
  rw [h, ← prod_const, ← prod_subset (subset_univ A)]
  · exact prod_congr rfl fun i hi => by simp [hi]
  · intro i _ hi; simp [hi]

theorem coeff_mean_sq (a : Fin n → ℝ) {d : ℝ} (hd : d ^ 2 ≤ 1) (A : Finset (Fin n)) :
    coeff (meanSign a d) A ^ 2 ≤
      (d ^ 2) ^ A.card * ∑ I, maskWeight d I * coeff (maskSign a I) A ^ 2 := by
  rw [coeff_mean, ← mask_contains]
  refine sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun I _ => ?_) (fun I _ => ?_) (fun I _ => ?_)
  · exact mul_nonneg (maskWeight_nonneg hd I) (by split_ifs <;> norm_num)
  · exact mul_nonneg (maskWeight_nonneg hd I) (sq_nonneg _)
  · refine le_of_eq ?_
    split_ifs with h
    · ring
    · push Not at h
      obtain ⟨i, hi, h⟩ := h
      rw [coeff_mask_zero a I hi (by simpa using h)]; ring

theorem energy_le_one (f : Cube n → ℝ) (hf : ∀ x, |f x| ≤ 1) : ∑ A, coeff f A ^ 2 ≤ 1 := by
  simp only [sq, ← parseval]
  rw [← Ex_const (n := n) (r := 1)]
  exact Ex_mono fun x => by nlinarith [abs_le.mp (hf x)]

theorem mean_tail (a : Fin n → ℝ) {d : ℝ} (hd : d ^ 2 ≤ 1) (k : ℕ)
    (s : Finset (Finset (Fin n))) (hs : ∀ A ∈ s, k ≤ A.card) :
    ∑ A ∈ s, coeff (meanSign a d) A ^ 2 ≤ (d ^ 2) ^ k := by
  calc
    _ ≤ ∑ A ∈ s, (d ^ 2) ^ k * ∑ I, maskWeight d I * coeff (maskSign a I) A ^ 2 := by
      refine sum_le_sum fun A hA => (coeff_mean_sq a hd A).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg d) hd (hs A hA))
        (sum_nonneg fun I _ => mul_nonneg (maskWeight_nonneg hd I) (sq_nonneg _))
    _ = (d ^ 2) ^ k * ∑ I, maskWeight d I * ∑ A ∈ s, coeff (maskSign a I) A ^ 2 := by
      simp only [← mul_sum]
      rw [sum_comm]
      simp only [← mul_sum]
    _ ≤ (d ^ 2) ^ k * ∑ I : Cube n, maskWeight d I * 1 := by
      gcongr with I
      · exact maskWeight_nonneg hd I
      · exact (sum_le_univ_sum_of_nonneg fun A => sq_nonneg _).trans
          (energy_le_one _ fun x => abs_sign_le _)
    _ = _ := by simp only [mul_one, maskWeight_total]

theorem abs_coeff_mean_single (a : Fin n → ℝ) {d : ℝ} (hd : d ^ 2 ≤ 1) (i : Fin n) :
    |coeff (meanSign a d) {i}| ≤ d ^ 2 := by
  have h : coeff (meanSign a d) {i} ^ 2 ≤ (d ^ 2) ^ 2 := by
    refine (coeff_mean_sq a hd {i}).trans ?_
    rw [card_singleton, pow_one, sq (d ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg d)
    have e (I : Cube n) : maskWeight d I * coeff (maskSign a I) {i} ^ 2 ≤
        maskWeight d I * (if ∀ j ∈ ({i} : Finset (Fin n)), I j = true then 1 else 0) := by
      refine mul_le_mul_of_nonneg_left ?_ (maskWeight_nonneg hd I)
      split_ifs with h
      · have h1 := (sum_le_univ_sum_of_nonneg (s := {({i} : Finset (Fin n))})
          (f := fun A => coeff (maskSign a I) A ^ 2) fun A => sq_nonneg _).trans
          (energy_le_one _ fun x => abs_sign_le _)
        rwa [sum_singleton] at h1
      · rw [coeff_mask_zero a I (mem_singleton_self i) (by simpa using h)]; norm_num
    refine (sum_le_sum fun I _ => e I).trans ?_
    rw [mask_contains, card_singleton, pow_one]
  exact abs_le_of_sq_le_sq h (sq_nonneg d)

/-- Split the sets into the empty one, the singletons and the rest. -/
theorem sum_sets (F : Finset (Fin n) → ℝ) :
    ∑ A, F A = F ∅ + ∑ i, F {i} + ∑ A ∈ univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card), F A := by
  have e : univ.filter (fun A : Finset (Fin n) => ¬ 2 ≤ A.card) =
      insert ∅ (univ.image fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, not_le, mem_insert, mem_image]
    constructor
    · intro h
      rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with h | h
      · exact Or.inl (card_eq_zero.mp (by omega))
      · obtain ⟨i, hi⟩ := card_eq_one.mp h
        exact Or.inr ⟨i, hi.symm⟩
    · rintro (rfl | ⟨i, rfl⟩) <;> simp
  rw [← sum_filter_not_add_sum_filter univ (fun A : Finset (Fin n) => 2 ≤ A.card) F, e,
    sum_insert (by simp), sum_image fun i _ j _ h => singleton_injective h]

/-- The normalized singleton coefficients of the averaged mask sign. -/
def maskDir (a : Fin n → ℝ) (d : ℝ) (i : Fin n) := coeff (meanSign a d) {i} / d

theorem maskDir_norm (a : Fin n → ℝ) {d : ℝ} (hd : 0 < d) (hd' : d ^ 2 ≤ 1) :
    dot (maskDir a d) (maskDir a d) ≤ 1 := by
  have h := mean_tail a hd' 1 (univ.image fun i : Fin n => ({i} : Finset (Fin n))) (by
    intro A hA; obtain ⟨i, -, rfl⟩ := mem_image.mp hA; simp)
  rw [sum_image fun i _ j _ h => singleton_injective h, pow_one] at h
  rw [dot_self_eq]
  simp only [maskDir, div_pow, ← sum_div]
  exact (div_le_one (by positivity)).mpr h

theorem maskDir_small (a : Fin n → ℝ) {d : ℝ} (hd : 0 < d) (hd' : d ^ 2 ≤ 1) (i : Fin n) :
    |maskDir a d i| ≤ d := by
  rw [maskDir, abs_div, abs_of_pos hd, div_le_iff₀ hd, ← sq]
  exact abs_coeff_mean_single a hd' i

/-- For every direction u, not only the normal. -/
theorem maskDir_test (a u : Fin n → ℝ) {d : ℝ} (hd : 0 < d) (hd' : d ^ 2 ≤ 1) :
    dot u (maskDir a d) ≤ sparseMean u d abs / d := by
  rw [le_div_iff₀ hd]
  have e : dot u (maskDir a d) * d =
      ∑ I, maskWeight d I * Ex (fun x => maskSign a I x * lin (maskVec u I) x) := by
    have h (I : Cube n) : Ex (fun x => maskSign a I x * lin (maskVec u I) x) =
        ∑ i, u i * coeff (maskSign a I) {i} := by
      rw [Ex_mul_lin]
      refine sum_congr rfl fun i _ => ?_
      rw [coeff_single]
      cases hi : I i
      · rw [← coeff_single, coeff_mask_zero a I (mem_singleton_self i) hi]; simp [maskVec, hi]
      · simp [maskVec, hi]
    simp only [h, mul_sum]
    rw [sum_comm, dot, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [maskDir, mul_assoc, div_mul_cancel₀ _ hd.ne', coeff_mean, mul_sum]
    exact sum_congr rfl fun I _ => by ring
  rw [e, sparseMean]
  refine sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (Ex_mono fun x => ?_)
    (maskWeight_nonneg hd' I)
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_sign_le _)

/-- (1.2): only the linear coefficients of a halfspace enter its small-noise disagreement. -/
theorem mask_bound (a : Fin n → ℝ) (s : ℝ) (hs : ∀ x, lin a x ≠ s) {d : ℝ}
    (hd : 0 < d) (hd' : d ^ 2 ≤ 1) :
    (1 - stab (1 - 2 * d ^ 2) (fun x => Real.sign (lin a x - s))) / 2 ≤
      d * dot (affineChow a s) (maskDir a d) + d ^ 2 := by
  rw [end_disagreement a s d hs, mul_div_cancel_left₀ _ two_ne_zero, parseval, sum_sets]
  have h0 : coeff (meanSign a d) ∅ = 0 := by
    rw [coeff_mean]; exact sum_eq_zero fun I _ => by rw [coeff_mask_empty, mul_zero]
  have h1 : ∑ i, coeff (fun x => Real.sign (lin a x - s)) {i} * coeff (meanSign a d) {i} =
      d * dot (affineChow a s) (maskDir a d) := by
    rw [dot, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [coeff_single, maskDir, affineChow]; field_simp
  rw [h0, mul_zero, zero_add, h1]
  gcongr
  set t := univ.filter (fun A : Finset (Fin n) => 2 ≤ A.card)
  have h2 := sum_mul_sq_le_sq_mul_sq t (coeff fun x => Real.sign (lin a x - s))
    (coeff (meanSign a d))
  have h3 := mean_tail a hd' 2 t (fun A hA => (mem_filter.mp hA).2)
  have h4 : ∑ A ∈ t, coeff (fun x => Real.sign (lin a x - s)) A ^ 2 ≤ 1 :=
    (sum_le_univ_sum_of_nonneg fun A => sq_nonneg _).trans
      (energy_le_one _ fun x => abs_sign_le _)
  refine le_of_sq_le_sq (h2.trans ?_) (sq_nonneg d)
  calc
    _ ≤ 1 * (d ^ 2) ^ 2 := mul_le_mul h4 h3 (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    _ = _ := one_mul _

end
end Halfspace.Noise
