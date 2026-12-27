import Noise.CrossConc
import Noise.Kernel

/-! Two moments: a pair of forms against the residual, and the move of a form under noise. -/
namespace Halfspace.Noise.Cross
open Real Finset
noncomputable section

private theorem half_exp (x : ℝ) : x ^ 2 / 2 ≤ exp |x| := by
  have := quadratic_le_exp_of_nonneg (abs_nonneg x)
  rw [sq_abs] at this
  linarith [abs_nonneg x]

/-- A product of two forms against the residual. -/
theorem res_two (est : EndEstimates) (q : EndCut) : ∃ C : ℝ, 0 < C ∧
    ∀ {n : ℕ → ℕ} (s : EndSeq n) (m : ℕ), 1 / 2 ≤ endMass (s.a m) (2 * s.b m) → ∀ v w,
      Ex (fun x => |s.res q m x| * (|lin v x| * |lin w x|)) ≤
        C * s.b m * (√(dot v v) * √(dot w w)) := by
  obtain ⟨A, hA, h⟩ := res_tail q 0
  obtain ⟨B, hB, h'⟩ := est.tilted 1
  refine ⟨2 * (A * B), by positivity, fun {n} s m hm v w => ?_⟩
  have key (v) (hv : dot v v ≤ 1) :
      Ex (fun x => |s.res q m x| * exp |lin v x|) ≤ A * B * s.b m := by
    have := h' (s.a m) v (s.b m) 0 (s.b_pos m) hm hv
    calc _ ≤ Ex (fun x => A * (exp |lin v x| / (1 + |(lin (s.a m) x - 0) / s.b m| ^ 2))) :=
          Ex_mono fun x => by
            rw [res_eq, sub_zero]
            have k := h (s.S m x / s.b m)
            rw [pow_zero, mul_one] at k
            calc _ ≤ A * (1 / (1 + |s.S m x / s.b m| ^ 2)) * exp |lin v x| :=
                  mul_le_mul_of_nonneg_right k (exp_pos _).le
              _ = _ := by rw [EndSeq.S]; ring
      _ ≤ _ := by rw [Ex_mul_left, mul_assoc]; gcongr
  rcases (dot_self_nonneg v).eq_or_lt with h0 | h0
  · rw [(dot_self_eq_zero v).mp h0.symm]; simp
  rcases (dot_self_nonneg w).eq_or_lt with h1 | h1
  · rw [(dot_self_eq_zero w).mp h1.symm]; simp
  have unit {v : Fin (n m) → ℝ} (h0 : 0 < dot v v) :
      dot ((√(dot v v))⁻¹ • v) ((√(dot v v))⁻¹ • v) ≤ 1 := by
    rw [dot_smul_left, dot_smul_right, ← mul_assoc, ← mul_inv, mul_self_sqrt h0.le,
      inv_mul_cancel₀ h0.ne']
  have e {v : Fin (n m) → ℝ} (h0 : 0 < dot v v) (x) :
      |lin v x| = √(dot v v) * |lin ((√(dot v v))⁻¹ • v) x| := by
    have hs := sqrt_pos.mpr h0
    rw [lin_smul, abs_mul, abs_of_pos (inv_pos.mpr hs), mul_inv_cancel_left₀ hs.ne']
  have k0 := key _ (unit h0)
  have k1 := key _ (unit h1)
  calc _ ≤ Ex (fun x => √(dot v v) * √(dot w w) * (|s.res q m x| * exp |lin ((√(dot v v))⁻¹ • v) x| +
          |s.res q m x| * exp |lin ((√(dot w w))⁻¹ • w) x|)) := Ex_mono fun x => by
        rw [e h0, e h1]
        set y := lin ((√(dot v v))⁻¹ • v) x
        set z := lin ((√(dot w w))⁻¹ • w) x
        have yz : |y| * |z| ≤ exp |y| + exp |z| := by
          have := half_exp y
          have := half_exp z
          nlinarith [sq_nonneg (|y| - |z|), sq_abs y, sq_abs z]
        calc _ = √(dot v v) * √(dot w w) * (|s.res q m x| * (|y| * |z|)) := by ring
          _ ≤ √(dot v v) * √(dot w w) * (|s.res q m x| * (exp |y| + exp |z|)) := by gcongr
          _ = _ := by ring
    _ ≤ _ := by
        rw [Ex_mul_left, Ex_add]
        have : 0 ≤ √(dot v v) * √(dot w w) := by positivity
        nlinarith [mul_le_mul_of_nonneg_left (add_le_add k0 k1) this]

variable {k : ℕ}

theorem T_add' (ρ : ℝ) (f g : Cube k → ℝ) (x : Cube k) :
    T ρ (fun y => f y + g y) x = T ρ f x + T ρ g x := by simp only [T, mul_add, Ex_add]

theorem T_mul' (ρ c : ℝ) (f : Cube k → ℝ) (x : Cube k) :
    T ρ (fun y => c * f y) x = c * T ρ f x := by
  simp only [T, ← Ex_mul_left]; exact Ex_congr fun y => by ring

theorem T_sum' (ρ : ℝ) (f : Fin k → Cube k → ℝ) (x : Cube k) :
    T ρ (fun y => ∑ i, f i y) x = ∑ i, T ρ (f i) x := by
  simp only [T, mul_sum]; exact Ex_sum univ fun i y => kernel ρ x y * f i y

theorem T_bit (ρ : ℝ) (i : Fin k) (x : Cube k) : T ρ (fun y => sg (y i)) x = ρ * sg (x i) := by
  have e (y : Cube k) : kernel ρ x y * sg (y i) =
      ∏ l, (1 + ρ * sg (x l) * sg (y l)) * (if l = i then sg (y l) else 1) := by
    rw [prod_mul_distrib, prod_ite_eq', ite_eq_left (mem_univ i), kernel]
  rw [T, Ex_congr e, Ex_prod fun l b => (1 + ρ * sg (x l) * sg b) * (if l = i then sg b else 1)]
  rw [show ρ * sg (x i) = ∏ l, (if l = i then ρ * sg (x l) else 1) by simp]
  refine prod_congr rfl fun l _ => ?_
  by_cases h : l = i <;> simp [h, sg] <;> ring

theorem T_pair (ρ : ℝ) {i j : Fin k} (hij : i ≠ j) (x : Cube k) :
    T ρ (fun y => sg (y i) * sg (y j)) x = ρ ^ 2 * (sg (x i) * sg (x j)) := by
  have e (y : Cube k) : kernel ρ x y * (sg (y i) * sg (y j)) =
      ∏ l, (1 + ρ * sg (x l) * sg (y l)) *
        ((if l = i then sg (y l) else 1) * (if l = j then sg (y l) else 1)) := by
    rw [prod_mul_distrib, prod_mul_distrib, prod_ite_eq', prod_ite_eq', ite_eq_left (mem_univ i),
      ite_eq_left (mem_univ j), kernel]
  rw [T, Ex_congr e, Ex_prod fun l b => (1 + ρ * sg (x l) * sg b) *
    ((if l = i then sg b else 1) * (if l = j then sg b else 1))]
  rw [show ρ ^ 2 * (sg (x i) * sg (x j)) =
    ∏ l, ((if l = i then ρ * sg (x l) else 1) * (if l = j then ρ * sg (x l) else 1)) by
      rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq', ite_eq_left (mem_univ i),
        ite_eq_left (mem_univ j)]; ring]
  refine prod_congr rfl fun l _ => ?_
  by_cases h : l = i
  · subst h; simp [hij, sg]; ring
  · by_cases h' : l = j
    · subst h'; simp [h, sg]; ring
    · simp [h, h', sg]; ring

theorem T_move (ρ : ℝ) (u : Fin k → ℝ) (x : Cube k) :
    T ρ (fun y => (lin u y - lin u x) ^ 2) x =
      (1 - ρ) ^ 2 * lin u x ^ 2 + (1 - ρ ^ 2) * dot u u := by
  have l1 : T ρ (lin u) x = ρ * lin u x := by
    have : lin u = fun y => ∑ i, u i * sg (y i) := rfl
    rw [this, T_sum']
    simp only [T_mul', T_bit, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have l2 : T ρ (fun y => lin u y ^ 2) x = ρ ^ 2 * lin u x ^ 2 + (1 - ρ ^ 2) * dot u u := by
    have e (y : Cube k) : lin u y ^ 2 = ∑ i, ∑ j, u i * u j * (sg (y i) * sg (y j)) := by
      rw [sq, lin, sum_mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    simp only [e, T_sum', T_mul']
    have e2 : dot u u = ∑ i, ∑ j, u i * u j * (if i = j then 1 else 0) := by simp [dot]
    rw [e2, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : i = j
    · subst h; simp only [sg_mul_self, T_const, ite_true]; ring
    · rw [T_pair ρ h, ite_eq_right h]; ring
  have e (y : Cube k) : (lin u y - lin u x) ^ 2 =
      lin u y ^ 2 + ((-2 * lin u x) * lin u y + lin u x ^ 2) := by ring
  simp only [e]
  rw [T_add', T_add' ρ (fun y => -2 * lin u x * lin u y), T_mul', T_const, l2, l1]
  ring

theorem T_abs_le {ρ : ℝ} (hρ : |ρ| ≤ 1) (f : Cube k → ℝ) (x : Cube k) {v : ℝ} (hv : 0 < v)
    (h : T ρ (fun y => f y ^ 2) x ≤ 4 * v ^ 2) : T ρ (fun y => |f y|) x ≤ 5 / 2 * v := by
  have p (y : Cube k) : |f y| ≤ 1 / (2 * v) * f y ^ 2 + v / 2 := by
    have : 1 / (2 * v) * f y ^ 2 + v / 2 - |f y| = (|f y| - v) ^ 2 / (2 * v) := by
      rw [← sq_abs (f y)]; field_simp; ring
    have : 0 ≤ (|f y| - v) ^ 2 / (2 * v) := by positivity
    linarith
  refine (T_mono hρ p x).trans ?_
  rw [T_add' ρ (fun y => 1 / (2 * v) * f y ^ 2), T_mul', T_const]
  calc _ ≤ 1 / (2 * v) * (4 * v ^ 2) + v / 2 := by gcongr
    _ = _ := by field_simp; norm_num

end
end Halfspace.Noise.Cross
