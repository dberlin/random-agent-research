module

public import SignTail
public import ParityDeficit
public import Expectation

@[expose] public section
namespace GeodesicConsensus.MarkedParity
open Finset Split SignTail
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private def marks (z : Word I) := univ.filter fun i => z i = true

omit [DecidableEq I] in
private lemma balance (x z : Word I) :
    score x z = 2 * (2 * (red (marks z) x : ℤ) - (marks z).card) + Fintype.card I - 2 * ones x := by
  have count : ((marks z).card : ℤ) = ∑ i, if z i = true then (1:ℤ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]; rfl
  rw [count,red,marks,sum_filter,ones,Nat.cast_sum,Nat.cast_sum]
  rw [show (Fintype.card I : ℤ) = ∑ _i : I, (1:ℤ) by simp]
  simp only [score,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  cases x i <;> cases z i <;> decide

private lemma fix_mark (A : Finset (Word I)) (g : Word I → Word I → ℝ) (q : ℝ)
    (mass : ∀ x ∈ A, Fintype.card (Word I) * q ≤ ∑ z, g z x) :
    ∃ z, A.card * q ≤ ∑ x ∈ A, g z x := by
  have h := sum_le_sum mass
  rw [sum_const,nsmul_eq_mul,sum_comm] at h
  by_contra! bad
  have lt := sum_lt_sum_of_nonempty (univ_nonempty : (univ : Finset (Word I)).Nonempty)
    (fun z _ => bad z)
  rw [sum_const,card_univ,nsmul_eq_mul,mul_left_comm] at lt
  exact (not_lt_of_ge h) lt

/-- One table for the whole layer, not one table per start. The threshold
    is chosen before the marks; the maximizing flip order need not be. -/
theorem witness {r : ℕ} (size : Fintype.card I = 2*r ∨ Fintype.card I = 2*r+1)
    {t : ℝ} (ht : 0 < t) (cap : t ≤ 1) (room : 8 ≤ Fintype.card I * t^2) :
    ∃ J : Finset I, Real.exp (-2 * (Fintype.card I * t^2)) ≤ layerMean r (fun x =>
      if Fintype.card I * t / 8 ≤ 2 * (deficit (table J r) x : ℝ) + 3 then (1:ℝ) else 0) := by
  let g := fun (z x : Word I) => if Fintype.card I * t / 8 ≤
    2 * (deficit (table (marks z) r) x : ℝ) + 3 then (1:ℝ) else 0
  have mass (x : Word I) (hx : x ∈ layer I r) :
      (Fintype.card (Word I) : ℝ) * Real.exp (-2 * (Fintype.card I * t^2)) ≤ ∑ z, g z x := by
    refine (large x ht cap room).trans (sum_le_sum fun z _ => ?_)
    have wt := mem_layer.mp hx
    have bound : score x z ≤ 2 * (deficit (table (marks z) r) x : ℤ) + 3 := by
      have le := (abs_le.mp (lower (marks z) r size x wt)).2
      rw [balance]; omega
    have le : (score x z : ℝ) ≤ 2 * (deficit (table (marks z) r) x : ℝ) + 3 := by exact_mod_cast bound
    unfold g
    split_ifs <;> linarith
  obtain ⟨z,h⟩ := fix_mark (layer I r) g _ mass
  refine ⟨marks z,?_⟩
  have pos : (0:ℝ) < (layer I r).card := Nat.cast_pos.mpr (card_pos.mpr (layer_nonempty (by omega)))
  rw [layerMean,le_div_iff₀ pos,mul_comm]
  exact h

end
end GeodesicConsensus.MarkedParity
