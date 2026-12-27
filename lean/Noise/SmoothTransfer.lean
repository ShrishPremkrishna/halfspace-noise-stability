import Noise.SmoothVariance
import Noise.SmoothProduct

/-! Putting conditional means and their linear approximation over the
same frequency integral. -/

namespace Halfspace.Noise.Smoothing
open Real Filter Finset MeasureTheory Topology
noncomputable section

variable {N : ℕ} {b p : ℝ} {a : ℝ → ℝ}

def cf (u : Fin N → ℝ) (t : ℝ) := ∏ i, cos (t * u i)
def linCF (p z t : ℝ) := gaussCF p t + z * t ^ 2 / 2 * gaussCF p t

theorem Band.test {f : ℝ → ℝ} (ha : Band b a) (hb : 0 < b) (hf : Continuous f) :
    IntegrableOn (fun t => a t * f t) (Set.Ioi 0) :=
  (band_of_support hb (ha.cont.mul hf)
    (fun t ht => by rw [Pi.mul_apply, ha.support t ht, zero_mul])).int.integrableOn

theorem synth_ex (ha : Band b a) (u : Fin N → ℝ) :
    Ex (fun x => synth a (lin u x)) =
      1 / π * ∫ t in Set.Ioi (0 : ℝ), a t * cf u t := by
  have hi (x : Cube N) : IntegrableOn (fun t => a t * cos (t * lin u x)) (Set.Ioi 0) := by
    simp only [mul_comm _ (lin u x)]
    exact (mul_cos_int ha.int _).integrableOn
  have h (t : ℝ) : a t * cf u t = Ex (fun x => a t * cos (t * lin u x)) := by
    rw [Ex_mul_left, end_ex_cos, cf]
  simp only [synth, Ex_mul_left]
  simp only [h, Ex, integral_div, integral_finsetSum _ (fun x _ => hi x)]

theorem conditional_eq (u : Fin N → ℝ) (I : Cube N) (hb : 0 < b) (v : ℝ) :
    conditional u I b v =
      1 + 1 / π * ∫ t in Set.Ioi (0 : ℝ), spec b v t * cf (unflipped u I) t := by
  unfold conditional
  simp only [slice_bounds.inversion b hb, Ex_add, Ex_const, synth_ex (spec_band hb v)]

theorem linear_eq (hb : 0 < b) (hp : 0 < p) (v z : ℝ) :
    F b p 0 v - z / (2 * p) * F b p 2 v =
      1 + 1 / π * ∫ t in Set.Ioi (0 : ℝ), spec b v t * linCF p z t := by
  have hi := spec_band hb v
  have h₁ : IntegrableOn (fun t => spec b v t * gaussCF p t) (Set.Ioi 0) :=
    hi.test hb (by unfold gaussCF; fun_prop)
  have h₂ : IntegrableOn (fun t => spec b v t * (-(p * t ^ 2) * gaussCF p t)) (Set.Ioi 0) :=
    hi.test hb (by unfold gaussCF; fun_prop)
  have eq (t : ℝ) : spec b v t * linCF p z t =
      spec b v t * gaussCF p t - z / (2 * p) *
        (spec b v t * (-(p * t ^ 2) * gaussCF p t)) := by
    unfold linCF
    field_simp
    ring
  simp only [eq, integral_sub h₁ (h₂.const_mul _), integral_const_mul,
    variance_formulas.zero b p hb hp, variance_formulas.two b p hb hp]
  ring

theorem transfer_eq (u : Fin N → ℝ) (I : Cube N) (hb : 0 < b) (hp : 0 < p) (v z : ℝ) :
    conditional u I b v - (F b p 0 v - z / (2 * p) * F b p 2 v) =
      1 / π * ∫ t in Set.Ioi (0 : ℝ), spec b v t * (cf (unflipped u I) t - linCF p z t) := by
  have h₁ : IntegrableOn (fun t => spec b v t * cf (unflipped u I) t) (Set.Ioi 0) :=
    (spec_band hb v).test hb (by unfold cf; fun_prop)
  have h₂ : IntegrableOn (fun t => spec b v t * linCF p z t) (Set.Ioi 0) :=
    (spec_band hb v).test hb (by unfold linCF gaussCF; fun_prop)
  rw [conditional_eq u I hb, linear_eq hb hp, add_sub_add_left_eq_sub, ← mul_sub,
    ← integral_sub h₁ h₂]
  simp only [mul_sub]

theorem unflipped_mass (u : Fin N → ℝ) (I : Cube N) (b : ℝ) :
    endMass u b - q u I ≤ endMass (unflipped u I) b := by
  rw [endMass, endMass, q, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  cases h : I i <;> simp [unflipped, maskVec, h]
  split <;> simp [sq_nonneg]

theorem unflipped_variance (u : Fin N → ℝ) (I : Cube N) :
    ∑ i, unflipped u I i ^ 2 = (∑ i, u i ^ 2) - q u I := by
  rw [q, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases h : I i <;> simp [unflipped, maskVec, h]

theorem unflipped_four (u : Fin N → ℝ) (I : Cube N) :
    ∑ i, unflipped u I i ^ 4 ≤ ∑ i, u i ^ 4 := by
  refine sum_le_sum fun i _ => ?_
  cases h : I i <;> simp [unflipped, h]
  positivity

theorem q_bounds (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1) (I : Cube N) :
    0 ≤ q u I ∧ q u I ≤ 1 := by
  have h := unflipped_variance u I
  rw [hu] at h
  exact ⟨sum_nonneg fun _ _ => sq_nonneg _, sub_nonneg.mp (h ▸
    (show 0 ≤ ∑ i, unflipped u I i ^ 2 from sum_nonneg fun _ _ => sq_nonneg _))⟩

theorem transfer_bound (u : Fin N → ℝ) (hu : ∑ i, u i ^ 2 = 1) (I : Cube N)
    (hq : q u I ≤ 1 / 8) {d : ℝ} (hd : d ^ 2 ≤ 1 / 16)
    (hm : 5 / 8 ≤ endMass u (2 * b)) {t : ℝ} (ht : b * |t| ≤ 1 / 50) :
    |cf (unflipped u I) t - linCF (1 - d ^ 2) (q u I - d ^ 2) t| ≤
      (2 * exp 1 * (∑ i, u i ^ 4) + (q u I - d ^ 2) ^ 2) *
        (t ^ 4 * exp (-t ^ 2 / 16)) := by
  have hs := end_sine_mass (unflipped u I) (c := b) (u := t)
    (by linarith [unflipped_mass u I (2 * b)]) (by linarith)
  have h₁ := cos_damped (unflipped u I) t
  rw [unflipped_variance, hu] at h₁
  have h₂ := gauss_taylor (p := 1 - d ^ 2) (z := q u I - d ^ 2)
    (by linarith) (by rw [abs_le]; constructor <;> linarith [(q_bounds u hu I).1, sq_nonneg d]) t
  rw [show 1 - d ^ 2 - (q u I - d ^ 2) = 1 - q u I by ring] at h₂
  rw [add_mul, ← mul_assoc ((q u I - d ^ 2) ^ 2)]
  refine (abs_sub_le _ (gaussCF (1 - q u I) t) _).trans (add_le_add (h₁.trans ?_) h₂)
  rw [← mul_assoc]
  gcongr 2 * exp 1 * ?_ * t ^ 4 * exp ?_
  · exact unflipped_four u I
  · linarith

end
end Halfspace.Noise.Smoothing
