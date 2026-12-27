import Noise.AssembleFirst

/-! The two derivative terms in the cross expectation. The same signed
fourth derivative handles both after one centered difference. -/
namespace Halfspace.Noise
open Real Finset
noncomputable section
variable {n : ℕ} {a : Fin n → ℝ} {h C r : ℝ}

def fourthTerm (a : Fin n → ℝ) (r : ℝ) :=
  Ex (fun x => Real.sign (lin a x) * iteratedDeriv 4 (H r 0) (lin (direction a) x))

def thirdTerm (a : Fin n → ℝ) (r : ℝ) :=
  Ex (fun x => Real.sign (lin a x) * Z (direction a) x *
    iteratedDeriv 3 (H r 0) (lin (direction a) x))

lemma signedFourth_estimate (p : RegularInput a h) (b : JetBound C r) :
    |Ex (fun x => signedFourth r (lin (direction a) x)) - constA r| ≤
      30 * (C*r^5) * (801*h) := by
  have hC := b.pos
  have hr := b.lo
  have e := stein_comparison n _ p.unit_u _ _ (by positivity) b.signedFourth_lip
  exact e.trans (mul_le_mul_of_nonneg_left ((sum_abs_cube _ p.unit_u).trans p.root_u) (by positivity))

lemma fourth_estimate (p : RegularInput a h) (b : JetBound C r) :
    |fourthTerm a r - constA r| ≤ 30000 * C * r^4 * h := by
  have hC := b.pos
  have hr := b.lo
  have hh := p.pos
  have hx (z : ℝ) : |iteratedDeriv 4 (H r 0) z| ≤ C*r^5 * |z|^1 := by
    have e := taylor0 (by positivity : 0 ≤ C*r^5) (H_iter_deriv r 0 4)
      (fun y => b.jet _ y 5 (by decide) (by decide)) 0 z
    rwa [zero_add, H_fourth_zero, sub_zero] at e
  have he : |fourthTerm a r - Ex (fun x => signedFourth r (lin (direction a) x))| ≤
      2 * (C*r^5) * (800*h) := by
    rw [fourthTerm, ← Ex_sub]
    refine (abs_Ex_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left p.mean_abs (by positivity)))
    rw [← Ex_mul_left]
    exact Ex_mono fun x => by
      simpa only [pow_one, signedFourth] using different_sign_cost a (direction a) x _
        (by positivity : 0 ≤ C*r^5) hx
  have h5 : r^5 ≤ r^4 := pow_le_pow_of_le_one hr b.hi (by decide)
  refine (abs_sub_le _ (Ex (fun x => signedFourth r (lin (direction a) x))) _).trans
    ((add_le_add he (signedFourth_estimate p b)).trans ?_)
  linarith [mul_le_mul_of_nonneg_right h5 (show 0 ≤ C*h by positivity),
    show 0 ≤ C*r^4*h by positivity]

lemma centered_Z (u : Fin n → ℝ) {m : ℝ} (hm : ∀ i, |u i| ≤ m) (b : JetBound C r) :
    |Ex (fun x => Z u x * signedThird r (lin u x)) -
      mass4 u * Ex (fun x => signedFourth r (lin u x))| ≤ 2 * (C*r^5) * (m * mass4 u) := by
  have hd : Differentiable ℝ (signedThird r) := fun y => (signedThird_deriv r y).differentiableAt
  have he : deriv (signedThird r) = signedFourth r := funext fun y => (signedThird_deriv r y).deriv
  have hC := b.pos
  have hr := b.lo
  have hi (i : Fin n) := centered_difference u i hd (by positivity : 0 ≤ C*r^5)
    (by rw [he]; exact b.signedFourth_lip)
  simp only [he] at hi
  have e (x : Cube n) : Z u x * signedThird r (lin u x) = signedThird r (lin u x) * Z u x := mul_comm _ _
  rw [Ex_congr e, Z, Ex_mul_lin, dot, mass4, sum_mul, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (sum_abs_fifth u hm)
    (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [show u i ^ 4 = u i ^ 3 * u i by ring, mul_assoc (u i ^ 3) (u i), ← mul_sub, abs_mul, abs_pow]
  exact (mul_le_mul_of_nonneg_left (hi i) (by positivity : 0 ≤ |u i|^3)).trans_eq (by ring)

lemma third_replacement (p : RegularInput a h) (b : JetBound C r) :
    |thirdTerm a r - iteratedDeriv 3 (H r 0) 0 * (mass4 (direction a) * √(W a)) -
      Ex (fun x => Z (direction a) x * signedThird r (lin (direction a) x))| ≤
      2 * (C*r^5) * (10^12*h*mass4 a) := by
  have hC := b.pos
  have hr := b.lo
  let q := iteratedDeriv 3 (H r 0)
  have hx (z : ℝ) : |q z - q 0| ≤ C*r^5 * |z|^2 := by
    have e := taylor1 (by positivity : 0 ≤ C*r^5) (H_iter_deriv r 0 3) (H_iter_deriv r 0 4)
      (fun y => b.jet _ y 5 (by decide) (by decide)) 0 z
    rwa [zero_add, H_fourth_zero, mul_zero, add_zero] at e
  rw [thirdTerm, ← Ex_sign_Z a p.unit, ← Ex_mul_left, ← Ex_sub, ← Ex_sub]
  refine (abs_Ex_le _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left p.mean_weighted (by positivity)))
  rw [← Ex_mul_left]
  apply Ex_mono
  intro x
  have ht := different_sign_cost a (direction a) x (fun z => q z - q 0)
    (by positivity : 0 ≤ C*r^5) hx
  have hm := mul_le_mul_of_nonneg_left ht (abs_nonneg (Z (direction a) x))
  rw [← abs_mul] at hm
  refine le_trans (le_of_eq (congrArg abs ?_)) (hm.trans_eq (by ring))
  unfold signedThird q
  ring

lemma D_eq (hc : GaussCoefficients) (hr : 0 ≤ r) (hr' : r < 1) :
    constD r = constA r + k0 * iteratedDeriv 3 (H r 0) 0 := by
  obtain ⟨hA,hD,-⟩ := hc.1 _ hr hr'
  rw [hD, hA, H_third_zero, ← k0_sq]
  have h1 : 0 < 1 + slope r ^ 2 := by positivity
  field_simp
  ring

lemma third_estimate (hc : GaussCoefficients) (p : RegularInput a h) (b : JetBound C r)
    (hr' : r < 1) :
    |thirdTerm a r - mass4 (direction a) * constD r| ≤ 10^18 * C * r^3 * h * mass4 a := by
  have hh := p.pos
  have hC := b.pos
  have hr := b.lo
  have hb := mass4_nonneg a
  have hu := mass4_nonneg (direction a)
  have h1 := third_replacement p b
  have h2 := centered_Z _ p.max_u b
  have h3 := mul_le_mul_of_nonneg_left (signedFourth_estimate p b) hu
  have h4 := mul_le_mul_of_nonneg_left
    (mul_le_mul (b.jet 0 0 3 (by decide) (by decide)) p.len (abs_nonneg _) (by positivity)) hu
  rw [← abs_of_nonneg hu, ← abs_mul] at h3
  rw [← abs_of_nonneg hu, ← abs_mul, ← abs_mul] at h4
  rw [abs_of_nonneg hu] at h3 h4
  have he := (abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add h1 h2)) ((abs_add_le _ _).trans (add_le_add h3 h4)))
  rw [D_eq hc hr hr']
  have h5 : r^5 ≤ r^3 := pow_le_pow_of_le_one hr b.hi (by decide)
  have hB := p.B
  refine le_trans (le_of_eq (congrArg abs ?_)) (he.trans ?_)
  · ring
  · calc
      _ ≤ 2 * (C*r^3) * (10^12*h*mass4 a) +
          2 * (C*r^3) * (801*h*(100000000000 * mass4 a)) +
          ((100000000000 * mass4 a) * (30 * (C*r^3) * (801*h)) +
           (100000000000 * mass4 a) * (C*r^3 * (72000*h))) := by gcongr
      _ ≤ _ := by linarith [show 0 ≤ C*r^3*h*mass4 a by positivity]

end
end Halfspace.Noise
