module
public import PairModel
public import TopCancel
public import TopMass
import all HalfDual

@[expose] public section
namespace PartialComposition.Secret.Linear.Pairs
open Finset ParityPrice
open scoped Classical
noncomputable section
variable {J B : Type} [Fintype J] [Fintype B] [Nonempty B]

private def target (x : Cube (J × B)) : ℝ := if (∀ i, ¬ ∀ b, x (i,b) = true) then 1 else 0

omit [Nonempty B] in
private theorem sign_abs (x : Cube (J × B)) : |fullSign x| = 1 := by
  simp [fullSign,abs_prod,abs_sgn]

/-- Off the valid blocks the average is exactly zero, so only the valid
    points, not the full cube, contribute to the error budget. -/
theorem necessary {d : ℕ} {ε : ℝ} (h : pinned J B d ε)
    (small : d < Fintype.card J * Fintype.card B) :
    1 ≤ ε * ((2:ℝ)^Fintype.card B - 1)^Fintype.card J := by
  obtain ⟨q,dq,near,zero⟩ := h
  rw [← Fintype.card_prod] at small
  have cancel := fullSign_cancel dq small
  calc
    1 = |∑ x : Cube (J × B), fullSign x * target x| := (block_mass (J:=J) (B:=B)).symm
    _ = |(∑ x, fullSign x * q x) - ∑ x, fullSign x * target x| := by
      rw [cancel,zero_sub,abs_neg]
    _ ≤ ∑ x : Cube (J × B), ε * target x := by
      rw [← sum_sub_distrib]
      apply (abs_sum_le_sum_abs ..).trans
      apply sum_le_sum
      intro x _
      rw [← mul_sub,abs_mul,sign_abs,one_mul]
      by_cases ok : broken x
      · simpa only [target,ite_eq_left (show ∀ i, ¬ ∀ b, x (i,b) = true from ok),mul_one] using near x ok
      · rw [zero x ok]
        unfold broken at ok
        rw [target,ite_eq_right ok]
        simp
    _ = _ := by rw [← mul_sum]; exact congrArg (ε * ·) (block_count (J:=J) (B:=B))

/-- Subtract the signed top coefficient uniformly on the support. This
    saturates the error bound and kills the sole full-degree monomial. -/
theorem attainable [Nonempty J] {ε : ℝ}
    (budget : 1 ≤ ε * ((2:ℝ)^Fintype.card B - 1)^Fintype.card J) :
    pinned J B (Fintype.card J * Fintype.card B - 1) ε := by
  let M := ((2:ℝ)^Fintype.card B - 1)^Fintype.card J
  have size : (∑ x : Cube (J × B), target x) = M := block_count
  have pos : 0 < M := by
    unfold M
    exact pow_pos (sub_pos.mpr (one_lt_pow₀ (by norm_num) Fintype.card_pos.ne')) _
  let a := ∑ x : Cube (J × B), fullSign x * target x
  have unit : |a| = 1 := block_mass (J:=J) (B:=B)
  let q := fun x : Cube (J × B) => target x - a / M * fullSign x * target x
  refine ⟨q,?_,?_,?_⟩
  · rw [← Fintype.card_prod]
    apply drop_top
    have term (x : Cube (J × B)) : fullSign x * q x = fullSign x * target x - a/M * target x := by
      have sq : fullSign x ^ 2 = 1 := by rw [← sq_abs,sign_abs]; norm_num
      unfold q
      linear_combination -(a / M * target x) * sq
    change (∑ x, fullSign x * q x) = 0
    simp_rw [term]
    rw [sum_sub_distrib, ← mul_sum, size, div_mul_cancel₀ _ pos.ne']
    exact sub_self a
  · intro x ok
    have one : target x = 1 := ite_eq_left ok
    unfold q
    rw [one,mul_one,sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,sign_abs,mul_one,
      abs_div,unit,abs_of_pos pos]
    exact (div_le_iff₀ pos).mpr budget
  · intro x bad
    have off : target x = 0 := ite_eq_right bad
    simp [q,off]

#check necessary
#print axioms necessary
#check attainable
#print axioms attainable
end
end PartialComposition.Secret.Linear.Pairs
