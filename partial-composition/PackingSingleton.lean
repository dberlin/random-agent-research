module

public import FractionalPacking

@[expose] public section
noncomputable section
namespace PartialComposition.FractionalPacking
open Finset
open scoped Classical
variable {I Ω : Type} [Fintype I] [Fintype Ω] {B : Bits I Ω} {f : Promise Ω} {x : Ω} {a : I → ℝ}

lemma total_bound (ha : ∀ i, 0 ≤ a i) : cost B f x a ≤ ∑ i, a i := by
  obtain ⟨p,hp,eq⟩ := (maximum B f x ha).1
  rw [← eq]
  apply le_trans _ (sum_le_sum (s:=univ) (fun i _ => hp.2.2 i))
  unfold load
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  by_cases hz : p z = 0
  · simp [hz]
  obtain ⟨b,c,hx,hz',ne⟩ := hp.opposite hz
  have diff : z ≠ x := fun e => ne (Option.some.inj (hz'.symm.trans ((congrArg f e).trans hx)))
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (B.inj.ne diff)
  have h : p z * flag (B.encode z i ≠ B.encode x i) ≤
      ∑ j, p z * flag (B.encode z j ≠ B.encode x j) := by
    refine single_le_sum (f:=fun j => p z * flag (B.encode z j ≠ B.encode x j))
      (fun j _ => mul_nonneg (hp.1 z) ?_) (mem_univ i)
    unfold flag; split <;> simp
  simpa only [flag,ite_eq_left hi,mul_one] using h

/-- Changing each individual bit can exhaust the entire capacity of that
    coordinate without consuming any of the other capacities. -/
theorem singleton_optimal (ha : ∀ i, 0 ≤ a i) (z : I → Ω) (opp : ∀ i, Opposite f x (z i))
    (one : ∀ i j, B.encode (z i) j ≠ B.encode x j ↔ j = i) : cost B f x a = ∑ i, a i := by
  let p (y : Ω) := ∑ i, if z i = y then a i else 0
  refine le_antisymm (total_bound ha) ((maximum B f x ha).2 ⟨p,⟨?_,?_,?_⟩,?_⟩)
  · intro y
    apply sum_nonneg
    intro i _
    split
    · exact ha i
    exact le_rfl
  · intro y hy
    exact sum_eq_zero fun i _ => ite_eq_right (fun e : z i = y => hy (e ▸ opp i))
  · intro j
    unfold load p
    simp only [sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true,flag,one,mul_ite,mul_one,mul_zero,le_refl]
  · unfold p
    rw [sum_comm]
    simp only [sum_ite_eq,mem_univ,ite_true]

end PartialComposition.FractionalPacking
