module
public import WeightedRotation

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Rotation
open Finset
open scoped InnerProductSpace

variable {N : ℕ}

def amp (t : Fin N → ℝ) (z : Cube (Fin N)) : ℝ := ∏ i, entry (t i) (z i)

def kernel (t u : Fin N → ℝ) (z w : Cube (Fin N)) : ℝ :=
  ∏ i, overlap (t i) (u i) (z i) (w i)

theorem amp_norm (t : Fin N → ℝ) : ∑ z, amp t z ^ 2 = 1 := by
  simp only [amp, ← prod_pow]
  rw [← Fintype.prod_sum (fun i (b : Bool) => entry (t i) b ^ 2)]
  apply prod_eq_one
  intro i _
  simpa [add_comm] using norm (t i)

theorem kernel_total (t u : Fin N → ℝ) :
    ∑ z, ∑ w, amp t z * amp u w * kernel t u z w = 1 := by
  rw [← amp_norm t]
  apply sum_congr rfl
  intro z _
  simp only [mul_assoc, ← mul_sum, sq]
  congr 1
  simp only [kernel, amp, mul_comm (entry _ _) (overlap _ _ _ _), ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (b : Bool) => overlap (t i) (u i) (z i) b * entry (u i) b)]
  simp only [first_column]

/-- Embed the tensor with the `i`th factor omitted by fixing that factor to `e_false`. -/
def middle (t : Fin N → ℝ) (i : Fin N) (z : Cube (Fin N)) :
    EuclideanSpace ℝ (Cube (Fin N)) :=
  WithLp.toLp 2 fun x => ∏ j, if j = i then (if x j then 0 else 1) else row (t j) (z j) (x j)

theorem middle_inner (t u : Fin N → ℝ) (i : Fin N) (z w : Cube (Fin N)) :
    ⟪middle t i z, middle u i w⟫_ℝ =
      ∏ j ∈ univ.erase i, overlap (t j) (u j) (z j) (w j) := by
  let f (j : Fin N) (b : Bool) : ℝ :=
    (if j = i then (if b then 0 else 1) else row (t j) (z j) b) *
    (if j = i then (if b then 0 else 1) else row (u j) (w j) b)
  simp only [PiLp.inner_apply, Real.inner_apply, middle, ← prod_mul_distrib]
  rw [← Fintype.prod_sum f, ← mul_prod_erase _ _ (mem_univ i)]
  have hi : ∑ b, f i b = 1 := by simp [f]
  rw [hi, one_mul]
  apply prod_congr rfl
  intro j hj
  simp only [f, ite_eq_right (mem_erase.mp hj).1, overlap]

theorem middle_same (t : Fin N → ℝ) (i : Fin N) (z w : Cube (Fin N)) (e : z i = w i) :
    ⟪middle t i z, middle t i w⟫_ℝ = if z = w then 1 else 0 := by
  rw [middle_inner]
  split
  · subst w
    simp [orthogonal]
  · next h =>
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have ne : j ≠ i := by rintro rfl; exact hj e
    exact prod_eq_zero (mem_erase.mpr ⟨ne, mem_univ j⟩) (by simp [orthogonal, hj])

#check amp_norm
#print axioms amp_norm
#check kernel_total
#print axioms kernel_total
#check middle_inner
#print axioms middle_inner
#check middle_same
#print axioms middle_same
end PartialComposition.Weighted.Rotation
