module

public import PromiseQuotientKernel

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset ProductLaw PriceDensity
open scoped Classical
variable {I : Type} [Fintype I] {K R : Finset (Finset I)}

/-- All members of every selected coset are retained, not merely the
representatives. This definition also handles the empty transversal. -/
def project (K R : Finset (Finset I)) (p : Cube I → ℝ) (x : Cube I) :=
  ∑ S ∈ R, ∑ Z ∈ K, walshCoeff p (symmDiff S Z) * walsh (symmDiff S Z) x

lemma project_coeff (c : Closed K) (sep : Separate K R) (p : Cube I → ℝ) (T : Finset I) :
    walshCoeff (project K R p) T = if ∃ S ∈ R, symmDiff S T ∈ K then walshCoeff p T else 0 := by
  have piece (S Z : Finset I) :
      walshCoeff (fun x => walshCoeff p (symmDiff S Z) * walsh (symmDiff S Z) x) T =
        if Z = symmDiff S T then walshCoeff p T else 0 := by
    rw [walshCoeff]
    simp only [mul_assoc,unifAvg_mul_left,walsh_orthog]
    by_cases e : symmDiff S Z = T
    · rw [e,ite_eq_left rfl,ite_eq_left ((move ..).mp e),mul_one]
    rw [ite_eq_right e,ite_eq_right (mt (move ..).mpr e),mul_zero]
  unfold project
  simp only [coeff_sum,piece,sum_ite_eq']
  by_cases hit : ∃ S ∈ R, symmDiff S T ∈ K
  · rw [ite_eq_left hit]
    obtain ⟨S,hS,h⟩ := hit
    rw [sum_eq_single_of_mem S hS,ite_eq_left h]
    intro A hA neq
    exact ite_eq_right fun a => neq (sep.unique c hA hS a h)
  rw [ite_eq_right hit]
  exact sum_eq_zero fun S hS => ite_eq_right fun e => hit ⟨S,hS,e⟩

lemma project_integral (K R : Finset (Finset I)) (p : Cube I → ℝ) (x : Cube I) :
    project K R p x = unifAvg (fun y => kernel R x y * (kernel K x y * p y)) := by
  have expand (y : Cube I) : kernel R x y * (kernel K x y * p y) =
      ∑ S ∈ R, ∑ Z ∈ K, walsh (symmDiff S Z) x * (p y * walsh (symmDiff S Z) y) := by
    unfold kernel
    rw [sum_mul]
    apply sum_congr rfl
    intro S _
    rw [sum_mul,mul_sum]
    apply sum_congr rfl
    intro Z _
    rw [← walsh_mul,← walsh_mul]
    ring
  simp_rw [expand]
  simp only [unifAvg_sum,unifAvg_mul_left,project,walshCoeff]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- The bound is independent of the size of the subgroup. -/
theorem project_bound (c : Closed K) (sep : Separate K R) {p : Cube I → ℝ} {a : ℝ}
    (ha : 0 ≤ a) (hp : ∀ x, |p x| ≤ a) (x : Cube I) :
    |project K R p x| ≤ Real.sqrt R.card * a := by
  let u (y : Cube I) := Real.sqrt (kernel K x y) * kernel R x y
  let v (y : Cube I) := Real.sqrt (kernel K x y) * p y
  have cs : unifAvg (fun y => u y*v y)^2 ≤
      unifAvg (fun y => u y^2) * unifAvg (fun y => v y^2) := by
    simp only [unifAvg,smul_eq_mul,mul_pow]
    rw [mul_mul_mul_comm _ (∑ y, u y^2),← sq]
    exact mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ u v) (sq_nonneg _)
  have dot (y) : u y*v y = kernel R x y * (kernel K x y * p y) := by
    unfold u v
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (kernel_positive c x y)]
    ring
  have energy : unifAvg (fun y => u y^2) = R.card := by
    simp only [u,mul_pow,Real.sq_sqrt (kernel_positive c x _)]
    exact kernel_energy c sep x
  have cap : unifAvg (fun y => v y^2) ≤ a^2 := by
    calc
      _ ≤ unifAvg (fun y => a^2 * kernel K x y) := by
        apply unifAvg_mono
        intro y
        unfold v
        rw [mul_pow,Real.sq_sqrt (kernel_positive c x y),mul_comm,← sq_abs (p y)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hp y) _) (kernel_positive c x y)
      _ = _ := by rw [unifAvg_mul_left,kernel_mass c,mul_one]
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp_rw [dot] at cs
  rw [← project_integral,energy] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg _))

end PartialComposition.PriceQuotient
