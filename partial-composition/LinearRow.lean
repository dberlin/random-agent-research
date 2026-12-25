module
public import ShareLaw
@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section
variable {A : Type} [Fintype A]

def plantedRow (p : ℝ) (w : A → ℝ) (x : Cube A) : ℝ :=
  ∑ a, uni A * w a * (∏ b : A, coin (if b = a then 1 else p) (x b))

private theorem total (q : A → ℝ) : ∑ x : Cube A, (∏ b, coin (q b) (x b)) = 1 := by
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun b z => coin (q b) z)]
  apply prod_eq_one; intro b _; simp [coin]

private theorem nonneg (q : A → ℝ) (hq : ∀ b, 0 ≤ q b ∧ q b ≤ 1) (x : Cube A) :
    0 ≤ ∏ b, coin (q b) (x b) := by
  apply prod_nonneg; intro b _
  exact ite_nonneg (hq b).1 (sub_nonneg.mpr (hq b).2)

variable [Nonempty A] {w : A → ℝ} {p : ℝ}

theorem plantedRow_le_one (hw : ∀ a, |w a| = 1) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∑ x, |plantedRow p w x| ≤ 1 := by
  let q (a b : A) : ℝ := if b = a then 1 else p
  have hq (a b : A) : 0 ≤ q a b ∧ q a b ≤ 1 := by
    unfold q; split <;> simp [hp,hp']
  have hu : 0 ≤ uni A := by unfold uni; positivity
  calc
    _ ≤ ∑ x : Cube A, ∑ a, |uni A * w a * (∏ b, coin (q a b) (x b))| :=
      sum_le_sum fun _ _ => abs_sum_le_sum_abs _ _
    _ = 1 := by
      rw [sum_comm, ← uniform (α := A)]
      apply sum_congr rfl; intro a _
      simp only [abs_mul, hw, abs_of_nonneg hu, abs_of_nonneg (nonneg (q a) (hq a) _),
        ← mul_sum, total, mul_one]

-- View one group as a slot with a singleton group index.
private def asRow : Cube A ≃ Row Unit A where
  toFun x i := x i.2
  invFun y b := y ((), b)
  left_inv _ := rfl
  right_inv _ := rfl

private def score (p : ℝ) (w : A → ℝ) (x : Row Unit A) :=
  ∑ a, uni A * w a * ratio p (fun _ => a) x

omit [Nonempty A] in
private theorem row_density (hp : 0 < p) (x : Cube A) :
    plantedRow p w x = mask p (asRow x) * score p w (asRow x) := by
  unfold plantedRow score
  rw [mul_sum]; apply sum_congr rfl; intro a _
  rw [mul_left_comm, density hp]
  simp [spread, Fintype.prod_prod_type, seeded, asRow]

-- Match the classical function-space enumeration used by ShareLaw.
local instance : DecidableEq Unit := fun a b => Classical.propDecidable (a = b)

private theorem score_second (hw : ∀ a, |w a| = 1) (hz : ∑ a, w a = 0) (hp : 0 < p) :
    ∑ x, mask p x * score p w x ^ 2 = uni A * (p⁻¹ - 1) := by
  let r (a : A) (x : Row Unit A) := ratio p (fun _ => a) x
  have inner (a : A) : ∑ x, mask p x * r a x * score p w x =
      uni A * w a * (p⁻¹ - 1) := by
    calc
      _ = ∑ b, uni A * w b * (∑ x, mask p x * (r a x * r b x)) := by
        unfold score
        simp only [mul_sum]
        rw [sum_comm]; apply sum_congr rfl; intro b _
        apply sum_congr rfl; intro x _; unfold r; ring
      _ = _ := by
        have pair (b : A) : ∑ x, mask p x * (r a x * r b x) =
            1 + (if a = b then p⁻¹ - 1 else 0) := by
          exact (overlap hp (fun _ : Unit => a) (fun _ => b)).trans (Fintype.prod_unique _)
        simp only [pair, mul_add, mul_one, sum_add_distrib, mul_ite, mul_zero]
        rw [← mul_sum, hz]; simp
  calc
    _ = ∑ a, uni A * w a * (∑ x, mask p x * r a x * score p w x) := by
      simp only [sq, ← mul_assoc, mul_sum]
      rw [sum_comm (s := (univ : Finset A))]
      apply sum_congr rfl; intro x _
      conv_lhs => lhs; rhs; unfold score
      rw [mul_sum, sum_mul]; apply sum_congr rfl; intro a _; unfold r; ring
    _ = ∑ _ : A, uni A * (uni A * (p⁻¹ - 1)) := by
      apply sum_congr rfl; intro a _; rw [inner]
      have hs : w a ^ 2 = 1 := by rw [← sq_abs, hw]; norm_num
      linear_combination uni A ^ 2 * (p⁻¹ - 1) * hs
    _ = _ := by rw [← sum_mul, uniform, one_mul]

theorem plantedRow_le_quarter (hw : ∀ a, |w a| = 1) (hz : ∑ a, w a = 0)
    (hsize : 16 ≤ (Fintype.card A : ℝ) * p) (hp : 0 < p) (hp' : p ≤ 1) :
    ∑ x, |plantedRow p w x| ≤ 1 / 4 := by
  have bound : uni A * (p⁻¹ - 1) ≤ 1 / 16 := by
    unfold uni
    have hc : 0 < (Fintype.card A : ℝ) := by positivity
    field_simp
    linarith
  calc
    _ = ∑ x : Row Unit A, |mask p x * score p w x| := by
      simp only [row_density hp]; exact Equiv.sum_comp asRow (fun x => |mask p x * score p w x|)
    _ ≤ ∑ x : Row Unit A, (2 * (mask p x * score p w x ^ 2) + mask p x * (1 / 8)) := by
      apply sum_le_sum; intro x _
      have hm := mask_pos hp.le hp' x
      rw [abs_mul, abs_of_nonneg hm, mul_left_comm, ← mul_add]
      apply mul_le_mul_of_nonneg_left _ hm
      nlinarith [sq_nonneg (|score p w x| - 1 / 4), sq_abs (score p w x)]
    _ ≤ _ := by
      have ht : ∑ x : Row Unit A, mask p x = 1 := mask_total (T := Unit) (A := A) p
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, score_second hw hz hp, ht]
      linarith

#check plantedRow
#check plantedRow_le_one
#check plantedRow_le_quarter
#print axioms plantedRow_le_one
#print axioms plantedRow_le_quarter
end
end PartialComposition.Secret.Linear
