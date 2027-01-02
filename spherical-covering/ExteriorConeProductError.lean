module

public import ExteriorConeContractNorm
public import ExteriorConePowerLift

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Finset Set

variable {a x X T : ℝ} {ι : Type*}

/-- The field error multiplies the original moment. The moment error
multiplies the replacement field, so the cross term is counted once. -/
theorem atOrder_product_error (order : ℕ) (hne : x ≠ a)
    {f f' fe fn ge gn : ℝ} {g g' : ℝ → ℝ}
    (hg : DifferentiableAt ℝ g a) (hg' : DifferentiableAt ℝ g' a)
    (hfe : |f-f'| ≤ fe) (hfn : |f'| ≤ fn)
    (hge : |atOrder order a x (fun z => g z - g' z)| ≤ ge)
    (hgn : |atOrder order a x g'| ≤ gn) :
    |atOrder order a x (fun z => f*g z - f'*g' z)| ≤ fe*(gn+ge) + fn*ge := by
  rw [atOrder_sub order hne hg hg'] at hge
  rw [atOrder_sub order hne (hg.const_mul f) (hg'.const_mul f'),
    atOrder_scale order hne hg, atOrder_scale order hne hg']
  have h : |atOrder order a x g| ≤ gn+ge := by
    have hs := (abs_add_le _ _).trans (add_le_add hge hgn)
    rwa [sub_add_cancel, add_comm ge] at hs
  rw [show f*atOrder order a x g - f'*atOrder order a x g' =
    (f-f')*atOrder order a x g + f'*(atOrder order a x g - atOrder order a x g') by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hfe h (abs_nonneg _) ((abs_nonneg _).trans hfe))
    (mul_le_mul hfn hge (abs_nonneg _) ((abs_nonneg _).trans hfn))

private lemma weighted (order : ℕ) (hne : x ≠ a) (s : Finset ι)
    (w : ι → ℝ) (F : ι → ℝ → ℝ) (M : ι → ℝ)
    (hw : ∀ i ∈ s, |w i| ≤ 1) (hd : ∀ i ∈ s, DifferentiableAt ℝ (F i) a)
    (h : ∀ i ∈ s, |atOrder order a x (F i)| ≤ M i) :
    |atOrder order a x (fun z => ∑ i ∈ s, w i * F i z)| ≤ ∑ i ∈ s, M i := by
  rw [atOrder_sum order hne s (fun i z => w i * F i z) (fun i hi => (hd i hi).const_mul _)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [atOrder_scale order hne (hd i hi), abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hw i hi)).trans (h i hi)

theorem atOrder_product_sum_error (order : ℕ) (hne : x ≠ a) (hT : |T| ≤ 1)
    (s : Finset ι) (p : ι → ℕ) {f f' fe fn ge gn : ι → ℝ} {g g' : ι → ℝ → ℝ}
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (g i) a) (hg' : ∀ i ∈ s, DifferentiableAt ℝ (g' i) a)
    (hfe : ∀ i ∈ s, |f i - f' i| ≤ fe i) (hfn : ∀ i ∈ s, |f' i| ≤ fn i)
    (hge : ∀ i ∈ s, |atOrder order a x (fun z => g i z - g' i z)| ≤ ge i)
    (hgn : ∀ i ∈ s, |atOrder order a x (g' i)| ≤ gn i) :
    |atOrder order a x (fun z => (∑ i ∈ s, T^p i * (f i * g i z)) -
      ∑ i ∈ s, T^p i * (f' i * g' i z))| ≤
      ∑ i ∈ s, (fe i * (gn i + ge i) + fn i * ge i) := by
  simp only [← sum_sub_distrib, ← mul_sub]
  refine weighted order hne s (fun i => T^p i) (fun i z => f i*g i z - f' i*g' i z) _ ?_ ?_ ?_
  · intro i _
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) hT
  · exact fun i hi => ((hg i hi).const_mul _).sub ((hg' i hi).const_mul _)
  exact fun i hi => atOrder_product_error order hne (hg i hi) (hg' i hi) (hfe i hi)
    (hfn i hi) (hge i hi) (hgn i hi)

/-- Sum the charges only after all signed contributions to a common
(tilt, radius) mode have been combined. -/
theorem atOrder_residual (order : ℕ) (hne : x ≠ a) (hT : T ∈ Icc (0:ℝ) 1) (hX : |X| ≤ 1)
    (J I : Finset ℕ) (r : ℕ → ℕ → ℝ → ℝ) {E : ℕ → ℕ → ℝ}
    (hd : ∀ j ∈ J, ∀ i ∈ I, DifferentiableAt ℝ (r j i) a)
    (he : ∀ j ∈ J, ∀ i ∈ I, |atOrder order a x (r j i)| ≤ E j i) :
    |atOrder order a x (fun z => ∑ j ∈ J, ∑ i ∈ I, cheb X i * cheb (2*T-1) j * r j i z)| ≤
      ∑ j ∈ J, ∑ i ∈ I, E j i := by
  have ht : |2*T-1| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hT.1,hT.2]
  rw [atOrder_sum order hne J (fun j z => ∑ i ∈ I, cheb X i * cheb (2*T-1) j * r j i z)
    (fun j hj => DifferentiableAt.fun_sum fun i hi => (hd j hj i hi).const_mul _)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  refine weighted order hne I (fun i => cheb X i * cheb (2*T-1) j) (r j) (E j) ?_
    (hd j hj) (he j hj)
  intro i _
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (cheb_bound ht j)).trans (cheb_bound hX i)

/-- Lift the power index before comparing to the signed Chebyshev reference.
Only the combined residual at each pair of frequencies needs a bound. -/
theorem atOrder_power_error (order : ℕ) (hne : x ≠ a) (hT : T ∈ Icc (0:ℝ) 1) (hX : |X| ≤ 1)
    (d : ℕ) (s : Finset ι) (p : ι → ℕ) (I : Finset ℕ) (hp : ∀ k ∈ s, p k ≤ d)
    (g : ι → ℕ → ℝ → ℝ) (q : ℕ → ℕ → ℝ → ℝ) {E : ℕ → ℕ → ℝ}
    (hg : ∀ k ∈ s, ∀ i ∈ I, DifferentiableAt ℝ (g k i) a)
    (hq : ∀ j ∈ range (d+1), ∀ i ∈ I, DifferentiableAt ℝ (q j i) a)
    (he : ∀ j ∈ range (d+1), ∀ i ∈ I, |atOrder order a x (fun z =>
      (∑ k ∈ s, (PowerLift.factor d (p k) j:ℝ) / 4^d * g k i z) - q j i z)| ≤ E j i) :
    |atOrder order a x (fun z => (∑ k ∈ s, ∑ i ∈ I, T^p k * cheb X i * g k i z) -
      ∑ j ∈ range (d+1), ∑ i ∈ I, cheb X i * cheb (2*T-1) j * q j i z)| ≤
      ∑ j ∈ range (d+1), ∑ i ∈ I, E j i := by
  let r := fun j i z => (∑ k ∈ s, (PowerLift.factor d (p k) j:ℝ) / 4^d * g k i z) - q j i z
  have eq (z : ℝ) : (∑ k ∈ s, ∑ i ∈ I, T^p k * cheb X i * g k i z) -
      (∑ j ∈ range (d+1), ∑ i ∈ I, cheb X i * cheb (2*T-1) j * q j i z) =
      ∑ j ∈ range (d+1), ∑ i ∈ I, cheb X i * cheb (2*T-1) j * r j i z := by
    simp only [r, mul_sub, sum_sub_distrib, mul_sum]
    apply congrArg (· - _)
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [PowerLift.power_eq (hp k hk) hT, sum_mul, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [eq]
  exact atOrder_residual order hne hT hX _ _ r (fun j hj i hi =>
    (DifferentiableAt.fun_sum fun k hk => (hg k hk i hi).const_mul _).sub (hq j hj i hi)) he

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
