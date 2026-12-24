module

public import ProbeShape
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace SliceCore.Block.Paired

/-- Multiply the paired charge by the excess height and use the fibre
    count to pay for the crossing and scalar generators together. -/
private theorem paired_height {j z d h g D H : ℕ} (jp : 0 < j) (high : j < z)
    (rect : j*z ≤ d*z+h*j+g) (bal : j+H = d+h+g)
    (paired : (z : ℝ) ≤ h * √D + g) (pos : 1 ≤ D) :
    (z : ℝ) - j ≤ H * √D := by
  have jp' : (1 : ℝ) ≤ j := by exact_mod_cast jp
  have high' : (j : ℝ) < z := by exact_mod_cast high
  have pay : ((h : ℝ) + g) * (z - (j : ℝ)) ≤ H * (z : ℝ) := by
    have count : (j : ℝ)*z ≤ d*z+h*(j : ℝ)+g := by exact_mod_cast rect
    have eq : (j : ℝ)+H = d+h+(g : ℝ) := by exact_mod_cast bal
    nlinarith only [count, congrArg (· * (z : ℝ)) eq,
      mul_le_mul_of_nonneg_left jp' (Nat.cast_nonneg (α := ℝ) g)]
  have root : 1 ≤ √(D : ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (Nat.cast_nonneg _), one_pow]
    exact_mod_cast pos
  have cost : (z : ℝ) ≤ (h+ (g : ℝ)) * √D := by
    rw [add_mul]
    exact paired.trans (add_le_add le_rfl (le_mul_of_one_le_right (Nat.cast_nonneg _) root))
  apply le_of_mul_le_mul_right _ (show 0 < (z : ℝ) by linarith only [jp', high'])
  calc
    _ ≤ (z - (j : ℝ)) * ((h + (g : ℝ)) * √D) :=
      mul_le_mul_of_nonneg_left cost (sub_nonneg.mpr high'.le)
    _ = ((h + (g : ℝ)) * (z - (j : ℝ))) * √D := by ring
    _ ≤ (H * (z : ℝ)) * √D := mul_le_mul_of_nonneg_right pay (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- The extra `2r` cells allowed by the local square cost at most two
    units on the square-root scale. -/
private theorem square_charge {r ℓ D : ℕ} (rank : (r-2)^2 ≤ 2*ℓ)
    (square : D ≤ ℓ+2*r) : √(D : ℝ) ≤ √(ℓ : ℝ) + 2 := by
  have hr : ((r-2 : ℕ) : ℝ) ≤ 2 * √(ℓ : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast (show (r-2)^2 ≤ 2^2*ℓ by omega)
  have hD : (D : ℝ) ≤ ℓ + 2 * ((r-2 : ℕ) : ℝ) + 4 := by
    exact_mod_cast (show D ≤ ℓ + 2*(r-2) + 4 by omega)
  apply le_of_sq_le_sq _ (by positivity)
  rw [Real.sq_sqrt (Nat.cast_nonneg _)]
  nlinarith only [hD, hr, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) ℓ)]

private theorem paired_product {W H ℓ : ℕ} (cost : (W : ℝ) ≤ H * √(ℓ : ℝ)) :
    27*W^2 ≤ 4*(H+ℓ)^3 := by
  have sq := pow_le_pow_left₀ (Nat.cast_nonneg _) cost 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at sq
  have am (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      27*a^2*b ≤ 4*(a+b)^3 := by
    nlinarith only [mul_nonneg (sq_nonneg (a-2*b)) (show 0 ≤ 4*a+b by positivity)]
  have h : 27*(W : ℝ)^2 ≤ 4*((H : ℝ)+ℓ)^3 := by
    linarith only [sq, am H ℓ (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
  exact_mod_cast h

/-- The paired height charge sharpens both the simplex arm and the band
    height after the singleton coordinates have been restored. -/
theorem paired_arm {q a b c d h g x y z X Y Z r j D : ℕ}
    (sum : a+b+c+d+h+g ≤ q) (lo : 2 ≤ x+y)
    (hx : X ≤ a+x) (hy : Y ≤ b+y) (hZ : Z ≤ c+z) (high : q < z)
    (rect : j*z ≤ d*z+h*j+g) (rank : 2*(x+y-1)+(r-2)^2 ≤ 2*j)
    (charge : z ≤ h*r+g) (paired : (z : ℝ) ≤ h * Real.sqrt D + g)
    (pos : 1 ≤ D) (square : D+x+y ≤ j+1+2*r) :
    27*(X+Y+Z-(2*q+1))^2 ≤ 4*(q+1-X-Y)^3 ∧
    27*(Z-2*q)^2 ≤ 4*(q+1-a-b-c-x-y)^3 := by
  have jp : 0 < j := by omega
  obtain ⟨cap,_⟩ := fibre_height (Q := d+h+g) le_rfl (by omega) jp rect charge
  let H := d+h+g-j
  let ℓ := j+1-x-y
  have height := paired_height jp (show j < z by omega) rect (show j+H = d+h+g by omega)
    paired pos
  have root := square_charge (r := r) (ℓ := ℓ) (D := D) (by omega) (by omega)
  have cost : ((z-(j+2*H) : ℕ) : ℝ) ≤ H * √(ℓ : ℝ) := by
    rcases le_total z (j+2*H) with hz | hz
    · rw [Nat.sub_eq_zero_of_le hz, Nat.cast_zero]
      positivity
    rw [Nat.cast_sub hz]
    push_cast
    nlinarith only [height, mul_le_mul_of_nonneg_left root (Nat.cast_nonneg (α := ℝ) H)]
  have prod := paired_product cost
  constructor
  · refine (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left ?_ 2)).trans
      (prod.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ?_ 3))) <;> omega
  · refine (Nat.mul_le_mul_left 27 (Nat.pow_le_pow_left ?_ 2)).trans
      (prod.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left ?_ 3))) <;> omega

#check paired_arm
#print axioms paired_arm
end SliceCore.Block.Paired
