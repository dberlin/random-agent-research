module
public import LinearRow
public import SparseTransfer
@[expose] public section
namespace PartialComposition.Secret.Linear
open Finset
open scoped Classical
noncomputable section
variable {T A : Type} [Fintype T] [Fintype A]

def charEval (w : T → A → ℝ) (p : ℝ) (f : Row T A → ℝ) :=
  ∑ x : T → A, (uni (T → A) * ∏ i, w i (x i)) * ∑ z, spread p x z * f z

private def flatten : (T → Cube A) ≃ Row T A where
  toFun := joint
  invFun z i a := z (i, a)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem char_mean (w : T → A → ℝ) (p : ℝ) (f : Row T A → ℝ) :
    charEval w p f = mean (fun i => plantedRow p (w i)) (fun y => f (joint y)) := by
  have hu : (∏ _ : T, uni A) = uni (T → A) := by
    simp [uni]
  unfold charEval mean
  simp only [mul_sum]
  rw [sum_comm, ← Equiv.sum_comp (flatten (T := T) (A := A))]
  apply sum_congr rfl; intro y _
  unfold plantedRow
  rw [Fintype.prod_sum (κ := fun _ => A), mul_sum]
  apply sum_congr rfl; intro x _
  rw [prod_mul_distrib, prod_mul_distrib, hu, spread, Fintype.prod_prod_type]
  simp only [seeded, flatten, mul_assoc]
  ac_rfl

variable (w : T → A → ℝ) {p : ℝ} {f : Row T A → ℝ} {d : ℕ}

theorem char_bound [Nonempty A] (hw : ∀ i a, |w i a| = 1)
    (hb : Fintype.card T / 4 ≤ #{i | ∑ a, w i a = 0}) (h8 : 8 ∣ Fintype.card T)
    (hp : 0 < p) (hp' : p ≤ 1) (hsize : 16 ≤ (Fintype.card A : ℝ) * p)
    (hf : ∀ z, |f z| ≤ 1) : |charEval w p f| ≤ (16 ^ (Fintype.card T / 8) : ℝ)⁻¹ := by
  rw [char_mean, mean]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ y : T → Cube A, ∏ i, |plantedRow p (w i) (y i)| := by
      apply sum_le_sum; intro y _; rw [abs_mul, ← abs_prod]
      exact mul_le_of_le_one_left (abs_nonneg _) (hf _)
    _ ≤ ∏ i, if ∑ a, w i a = 0 then (1 / 4 : ℝ) else 1 := by
      rw [← Fintype.prod_sum (fun i z => |plantedRow p (w i) z|)]
      apply prod_le_prod₀ (fun _ _ => by positivity); intro i _
      split
      · exact plantedRow_le_quarter (hw i) ‹_› hsize hp hp'
      · exact plantedRow_le_one (hw i) hp.le hp'
    _ ≤ _ := by
      rw [← prod_filter, prod_const]
      have he : Fintype.card T / 4 = 2 * (Fintype.card T / 8) := by omega
      apply le_trans (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num) hb)
      rw [he, pow_mul, one_div, inv_pow, inv_pow]; norm_num

private theorem balanced_zero {v : A → ℝ} (hv : ∑ a, v a = 0) :
    ∑ z, plantedRow 0 v z = 0 := by
  have total (a : A) : ∑ z : Cube A, (∏ b, coin (if b = a then 1 else 0) (z b)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun b z => coin (if b = a then 1 else 0) z)]
    apply prod_eq_one; intro b _; simp [coin]
  unfold plantedRow
  rw [sum_comm]; simp only [← mul_sum, total, mul_one, hv, mul_zero]

theorem char_low (hb : Fintype.card T / 4 ≤ #{i | ∑ a, w i a = 0})
    (hd : d < Fintype.card T / 4) (hf : Deg (ordinary _).coord d f) : charEval w 0 f = 0 := by
  let S : Finset T := {i | ∑ a, w i a = 0}
  let μ := fun i => plantedRow 0 (w i)
  let ν := fun i => if i ∈ S then μ i else 0
  have hz : ∀ i, Vanishes (ν i) 1 := by
    intro i; apply vanishes_one
    by_cases hi : i ∈ S
    · simp only [ν, ite_eq_left hi]; exact balanced_zero (mem_filter.mp hi).2
    · simp [ν, hi]
  have he : chooseRows μ ν S = μ := by
    funext i; by_cases hi : i ∈ S <;> simp [chooseRows, ν, hi]
  rw [char_mean, show (fun i => plantedRow 0 (w i)) = chooseRows μ ν S from he.symm]
  exact cancels μ ν S (by simpa using hd.trans_le hb) hz f hf

#check charEval
#check char_bound
#check char_low
#print axioms char_bound
#print axioms char_low
end
end PartialComposition.Secret.Linear
