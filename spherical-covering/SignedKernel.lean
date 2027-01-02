module

public import SignedScore

@[expose] public section
noncomputable section
namespace SphericalCovering.SignedScore
open Finset

/-! A finite proof of the pair-loss inequality. We only need the quadratic
form on the vector of ones, so an entrywise minorant by a positive kernel
suffices. The Cauchy kernel is eliminated one pivot at a time. -/

variable {ι : Type*} {ν : ℝ}

private lemma cauchy (s : Finset ι) (a : ι → ℝ) (ha : ∀ i, 0 < a i) (v : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, v i * v j / (a i + a j) := by
  classical
  induction s using Finset.induction_on generalizing v with
  | empty => simp
  | @insert k s hk ih =>
    let w := fun i => v i / (a i + a k)
    let u := fun i => w i * (a i - a k)
    have h (i j) : v i * v j / (a i + a j) =
        2 * a k * w i * w j + u i * u j / (a i + a j) := by
      have hi := ha i
      have hj := ha j
      have h₀ := ha k
      unfold u w
      field_simp
      ring
    simp_rw [h, Finset.sum_add_distrib]
    apply add_nonneg
    · simp only [← Finset.mul_sum, ← Finset.sum_mul]
      have h₀ := ha k
      rw [mul_assoc, ← sq]
      positivity
    · have h₀ : u k = 0 := by simp [u]
      simpa only [Finset.sum_insert hk,h₀,zero_mul,mul_zero,zero_div,Finset.sum_const_zero,
        zero_add] using (show 0 ≤ ∑ i ∈ s, ∑ j ∈ s, u i * u j / (a i + a j) from ih u)

private def g (ν x : ℝ) := x / (2+ν*|x|)
private def a (ν x : ℝ) := 1+ν*|x|
private def kernel (ν x y : ℝ) :=
  2*g ν x*g ν y + 4*(g ν x*g ν y / (a ν x + a ν y))

private lemma positive_side (hν : 0 ≤ ν) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    kernel ν (x+y) y ≤ loss ν (x+y) + loss ν y - loss ν (x+y-y) := by
  let err := 2*ν*y^2*(ν^2*x^3+3*ν^2*x^2*y+2*ν^2*x*y^2+6*ν*x^2+12*ν*x*y+4*ν*y^2+12*x+8*y) /
    ((2+ν*x)*(2+ν*y)*(2+ν*(x+y))*(2+ν*(x+2*y)))
  have he : 0 ≤ err := by unfold err; positivity
  have hid : loss ν (x+y) + loss ν y - loss ν (x+y-y) - kernel ν (x+y) y = err := by
    simp only [loss,kernel,g,a,add_sub_cancel_right,abs_of_nonneg (add_nonneg hx hy),
      abs_of_nonneg hx,abs_of_nonneg hy]
    rw [show 1+ν*(x+y)+(1+ν*y) = 2+ν*(x+2*y) by ring]
    unfold err
    field_simp
    ring
  exact sub_nonneg.mp (hid.symm ▸ he)

private lemma oriented (hν : 0 ≤ ν) {x y : ℝ} (hy : |y| ≤ x) :
    kernel ν x y ≤ loss ν x + loss ν y - loss ν (x-y) := by
  rcases le_total 0 y with h | h
  · rw [abs_of_nonneg h] at hy
    simpa only [sub_add_cancel] using positive_side hν (sub_nonneg.mpr hy) h
  · have hx := (abs_nonneg y).trans hy
    obtain ⟨z,hz,rfl⟩ : ∃ z : ℝ, 0 ≤ z ∧ y = -z := ⟨-y,neg_nonneg.mpr h,(neg_neg y).symm⟩
    apply le_of_eq
    simp only [kernel,g,a,loss,abs_of_nonneg hx,abs_neg,abs_of_nonneg hz,sub_neg_eq_add,
      abs_of_nonneg (add_nonneg hx hz)]
    rw [show 1+ν*x+(1+ν*z) = 2+ν*(x+z) by ring]
    field_simp
    ring

private lemma minorant (hν : 0 ≤ ν) (x y : ℝ) :
    kernel ν x y ≤ loss ν x + loss ν y - loss ν (x-y) := by
  wlog h : |y| ≤ |x| generalizing x y
  · have hh := this y x (le_of_not_ge h)
    rw [show kernel ν x y = kernel ν y x by unfold kernel; rw [add_comm (a ν x)]; ring,
      add_comm (loss ν x), show loss ν (x-y) = loss ν (y-x) by
        rw [loss,loss,abs_sub_comm,sub_sq_comm]]
    exact hh
  rcases le_total 0 x with hx | hx
  · exact oriented hν ((abs_of_nonneg hx) ▸ h : |y| ≤ x)
  · have hh := oriented hν (x := -x) (y := -y) (by rwa [abs_neg, ← abs_of_nonpos hx])
    simpa only [kernel,g,a,loss,abs_neg,neg_div,neg_mul,mul_neg,neg_neg,neg_sq,
      show -x - -y = -(x-y) by ring] using hh

/-- Uniform ordered pairs, including ties. The `y i` may already have
been centered at any common value. -/
theorem pair_loss (hν : 0 ≤ ν) (s : Finset ι) (y : ι → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, loss ν (y i-y j) ≤ 2*s.card*∑ i ∈ s, loss ν (y i) := by
  have hc := cauchy s (fun i => a ν (y i)) (fun i => by unfold a; positivity)
    (fun i => g ν (y i))
  have hk : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, kernel ν (y i) (y j) := by
    simp only [kernel, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    apply add_nonneg
    · rw [mul_assoc, ← sq]; positivity
    · exact mul_nonneg (by norm_num) hc
  have h := Finset.sum_le_sum (s := s) fun i _ =>
    Finset.sum_le_sum (s := s) fun j _ => minorant hν (y i) (y j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← Finset.mul_sum] at h
  linarith only [hk,h]

end SphericalCovering.SignedScore
