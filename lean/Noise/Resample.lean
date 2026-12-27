import Noise.Kernel

/-! Resampling a coordinate under the product density, using the two ends of an edge. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ}

def bitAvg (p : ℝ) (G : ℝ → ℝ) : ℝ :=
  ((1+p) * G 1 + (1-p) * G (-1)) / 2

theorem abs_bitAvg_le {p C : ℝ} (hp : |p| ≤ 1) {G : ℝ → ℝ}
    (h : ∀ e : ℝ, |e| = 1 → |G e| ≤ C) : |bitAvg p G| ≤ C := by
  obtain ⟨h1, h2⟩ := abs_le.mp hp
  have ha := mul_le_mul_of_nonneg_left (h 1 (by norm_num)) (show 0 ≤ 1+p by linarith)
  have hb := mul_le_mul_of_nonneg_left (h (-1) (by norm_num)) (sub_nonneg.mpr h2)
  rw [bitAvg, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1+p by linarith), abs_of_nonneg (sub_nonneg.mpr h2)]
  linarith

theorem T_abs_bound {t C : ℝ} (ht : |t| ≤ 1) {g : Cube n → ℝ} (h : ∀ y, |g y| ≤ C)
    (x : Cube n) : |T t g x| ≤ C :=
  (abs_T_le ht g x).trans ((T_mono ht (g := fun _ => C) h x).trans_eq (T_const t C x))

theorem T_add (t : ℝ) (f g : Cube n → ℝ) (x : Cube n) :
    T t (fun y => f y + g y) x = T t f x + T t g x := by simp only [T, mul_add, Ex_add]

theorem T_sub (t : ℝ) (f g : Cube n → ℝ) (x : Cube n) :
    T t (fun y => f y - g y) x = T t f x - T t g x := by simp only [T, mul_sub, Ex_sub]

theorem T_mul (t c : ℝ) (f : Cube n → ℝ) (x : Cube n) :
    T t (fun y => c * f y) x = c * T t f x := by
  simp only [T, ← Ex_mul_left]
  exact Ex_congr fun y => by ring

theorem T_sum {ι : Type*} (t : ℝ) (s : Finset ι) (f : ι → Cube n → ℝ) (x : Cube n) :
    T t (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, T t (f i) x := by
  simp only [T, mul_sum]
  exact Ex_sum s (fun i y => kernel t x y * f i y)

theorem Ex_edge (i : Fin n) (g : Cube n → ℝ) :
    Ex g = Ex (fun y => (g y + g (fl i y)) / 2) := by
  rw [Ex_div, Ex_add, Ex_equiv]; ring

theorem T_resample (t : ℝ) (x : Cube n) (i : Fin n) (w : Cube n → ℝ)
    (hw : ∀ y, w (fl i y) = w y) (F : ℝ → ℝ → ℝ) :
    T t (fun y => F (w y) (sg (y i))) x =
      T t (fun y => bitAvg (t * sg (x i)) (F (w y))) x := by
  let k := fun y : Cube n => ∏ j ∈ univ.erase i, (1 + t * sg (x j) * sg (y j))
  have he (y : Cube n) : kernel t x y = (1 + t * sg (x i) * sg (y i)) * k y :=
    (mul_prod_erase _ _ (mem_univ i)).symm
  have hk (y : Cube n) : k (fl i y) = k y := by
    refine prod_congr rfl fun j hj => ?_
    rw [sg_fl, ite_eq_right (mem_erase.mp hj).1]
  unfold T
  conv_lhs => rw [Ex_edge i]
  conv_rhs => rw [Ex_edge i]
  refine Ex_congr fun y => ?_
  simp only [he, hw, hk, sg_fl, ite_true, bitAvg]
  cases y i <;> simp only [show sg true = 1 from rfl, show sg false = -1 from rfl, neg_neg] <;> ring

def centered (p u e : ℝ) : ℝ := u * (e - p)
def variance (p u : ℝ) : ℝ := (1-p^2) * u^2
def skew (p u : ℝ) : ℝ := -2*p*(1-p^2) * u^3
def cumulant (p u : ℝ) : ℝ := -2*(1-p^2)*(1-3*p^2) * u^4

theorem centered_moments (p u : ℝ) :
    bitAvg p (centered p u) = 0 ∧
    bitAvg p (fun e => centered p u e ^ 2) = variance p u ∧
    bitAvg p (fun e => centered p u e ^ 3) = skew p u ∧
    bitAvg p (fun e => centered p u e ^ 4) - 3 * variance p u ^ 2 = cumulant p u := by
  unfold bitAvg centered variance skew cumulant
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem abs_centered_le {p e : ℝ} (hp : |p| ≤ 1) (he : |e| = 1) (u : ℝ) :
    |centered p u e| ≤ 2 * |u| := by
  rw [centered, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [abs_sub e p]) (abs_nonneg _)

theorem tilt_abs (t : ℝ) (b : Bool) : |t * sg b| = |t| := by rw [abs_mul, abs_sg, mul_one]

theorem variance_tilt (t u : ℝ) (b : Bool) :
    variance (t * sg b) u = (1-t^2)*u^2 := by rw [variance, mul_pow, sg_sq, mul_one]

theorem skew_tilt (t u : ℝ) (b : Bool) :
    skew (t * sg b) u = -2*t*(1-t^2)*u^3*sg b := by rw [skew, mul_pow, sg_sq]; ring

theorem cumulant_tilt (t u : ℝ) (b : Bool) :
    cumulant (t * sg b) u = -2*(1-t^2)*(1-3*t^2)*u^4 := by
  rw [cumulant, mul_pow, sg_sq, mul_one]

def Y (t : ℝ) (u : Fin n → ℝ) (x : Cube n) (i : Fin n) (y : Cube n) :=
  centered (t * sg (x i)) (u i) (sg (y i))

def W₀ (t : ℝ) (u : Fin n → ℝ) (x y : Cube n) := lin u y - t * lin u x

theorem W₀_eq (t : ℝ) (u : Fin n → ℝ) (x y : Cube n) :
    W₀ t u x y = ∑ i, Y t u x i y := by
  simp only [W₀, lin, Y, centered, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem rest_fl (t : ℝ) (u : Fin n → ℝ) (x : Cube n) (i : Fin n) (y : Cube n) :
    W₀ t u x (fl i y) - Y t u x i (fl i y) = W₀ t u x y - Y t u x i y := by
  simp only [W₀, Y, centered, lin_fl, sg_fl, ite_true]
  ring

theorem T_centered_bound {t C : ℝ} (ht : |t| ≤ 1) (u : Fin n → ℝ) (x : Cube n)
    (i : Fin n) (F : ℝ → ℝ → ℝ)
    (h : ∀ w : ℝ, |bitAvg (t * sg (x i)) (fun e =>
      F (w + centered (t * sg (x i)) (u i) e) (centered (t * sg (x i)) (u i) e))| ≤ C) :
    |T t (fun y => F (W₀ t u x y) (Y t u x i y)) x| ≤ C := by
  have e := T_resample t x i (fun y => W₀ t u x y - Y t u x i y) (rest_fl t u x i) (fun w e =>
    F (w + centered (t * sg (x i)) (u i) e) (centered (t * sg (x i)) (u i) e))
  change T t (fun y => F (W₀ t u x y - Y t u x i y + Y t u x i y) (Y t u x i y)) x = _ at e
  simp only [sub_add_cancel] at e
  rw [e]
  exact T_abs_bound ht (fun y => h _) x

end
end Halfspace.Noise
