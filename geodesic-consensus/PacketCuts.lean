module

public import ActivePacket

@[expose] public section
namespace GeodesicConsensus.Reference
open Finset
noncomputable section

/-- Each interval contains `extra + 1` pairs. Slots not needed by the
partition keep their original orientation. -/
structure Cuts (k b P : ℕ) where
  count : ℕ
  fits : count ≤ P
  cut : Fin (count+1) → ℕ
  extra : Fin count → ℕ
  zero : cut 0 = 0
  last : cut (Fin.last count) = k
  step : ∀ i, cut i.succ = cut i.castSucc + extra i + 1
  bound : ∀ i, cut i.castSucc + extra i < k
  cap : ∀ i, extra i + 1 ≤ b

namespace Cuts
variable {k b P : ℕ}

/-- Stop at the first multiple reaching k, truncating only the final interval. -/
theorem exists_cuts (room : k ≤ P*b) : Nonempty (Cuts k b P) := by
  have h : ∃ n, k ≤ n*b := ⟨P,room⟩
  let m := Nat.find h
  let c := fun i : Fin (m+1) => min (i.val*b) k
  have facts (i : Fin m) : c i.castSucc < c i.succ ∧ c i.succ ≤ c i.castSucc + b ∧ c i.succ ≤ k := by
    have lt : i.val*b < k := Nat.lt_of_not_ge (Nat.find_min h i.isLt)
    have pos : 0 < b := by
      by_contra! hb
      rw [Nat.eq_zero_of_le_zero hb,mul_zero] at room
      omega
    simp only [c,Fin.val_castSucc,Fin.val_succ,Nat.succ_mul]
    omega
  refine ⟨⟨m,Nat.find_min' h room,c,fun i => c i.succ - c i.castSucc - 1,
    by simp [c],?_,?_,?_,?_⟩⟩
  · exact min_eq_right (Nat.find_spec h)
  all_goals intro i; have := facts i; omega

variable (C : Cuts k b P)

def slot (i : Fin C.count) : Fin P := ⟨i.val,lt_of_lt_of_le i.isLt C.fits⟩

theorem length : ∑ i, (2*C.extra i+2) = 2*k := by
  have total := congrArg (fun g : Fin C.count → ℕ => ∑ i, g i) (funext C.step)
  have ends := (Fin.sum_univ_castSucc C.cut).symm.trans (Fin.sum_univ_succ C.cut)
  rw [C.zero,C.last,zero_add] at ends
  simp only [sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at total ⊢
  omega

variable {I : Type} [Fintype I] [DecidableEq I] {S : Word I} (O : ActiveOrder S k)

/-- Each packet can use a different menu. The missing boundary prices are
nonnegative, even when the last lower population is exhausted. -/
theorem price {A : Fin C.count → Type} [∀ i, Fintype (A i)]
    (D : ∀ i, Menu I (A i)) (rev : ∀ i x j, (D i).event (flip x j) j = (D i).event x j) :
    (∑ i, ∑ z ∈ range (2*C.extra i+1),
      ((O.packet (D i) (C.bound i) (rev i)).turn z).scale⁻¹) ≤ ActiveOrder.potential S k := by
  let f := fun i => ActiveOrder.potential S (C.cut i)
  have localCost (i : Fin C.count) : f i.castSucc + (∑ z ∈ range (2*C.extra i+1),
      ((O.packet (D i) (C.bound i) (rev i)).turn z).scale⁻¹) ≤ f i.succ := by
    unfold f
    rw [C.step,← O.packet_price (D i) (rev i) (C.bound i)]
    exact le_add_of_nonneg_right (by unfold splitCost; positivity)
  have total := sum_le_sum (s := univ) (fun i _ => localCost i)
  rw [sum_add_distrib] at total
  have ends := (Fin.sum_univ_castSucc f).symm.trans (Fin.sum_univ_succ f)
  have init : f 0 = 0 := by simp [f,C.zero,ActiveOrder.potential,splitSum]
  have final : f (Fin.last C.count) = ActiveOrder.potential S k := by unfold f; rw [C.last]
  rw [init,final,zero_add] at ends
  rw [← ends] at total
  exact le_of_add_le_add_left total

end Cuts
end
end GeodesicConsensus.Reference
