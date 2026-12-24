import ProgramShatter
import SauerTail
import OutsidePin

namespace DepthThree
open Finset Classical

/-- The diagonal count charges small program sets by their total weight, and large
sets by the maximum number of rows that shatter one common set. The program
extensions may depend on the row, but not on the later choice of column. -/
theorem diagonal_release {K U : ℕ} (s : ℕ) (μ : (Fin K → Bool) → ℕ)
    (F : (Fin K → Bool) → Finset (Fin K → Fin 16)) (cap : ∀ r, μ r ≤ U)
    (rich : (∑ r, μ r) * (∑ S ∈ (univ : Finset (Finset (Fin K))).filter
        (fun S => S.card ≤ K / 32), 15 ^ (K - S.card)) +
        2 ^ (K - (K / 32 + 1)) * smallSets (K / 32 + 1) s * U * 16 ^ K <
      ∑ r, μ r * (F r).card) :
    ∃ S : Finset (Fin K), S.card = K / 32 + 1 ∧
      ∃ J ⊆ S, J.card = s + 1 ∧ ∃ Γ : Finset (Fin K → Bool), ShattersB Γ J ∧
        (∀ r ∈ Γ, 0 < μ r ∧ ShattersQ (F r) S) ∧
        ∀ v ∈ Γ, ∀ w ∈ Γ, ∀ i ∉ S, v i = w i := by
  let rows := fun S => univ.filter fun r => 0 < μ r ∧ ShattersQ (F r) S
  let B := 2 ^ (K - (K / 32 + 1)) * smallSets (K / 32 + 1) s
  suffices hit : ∃ S : Finset (Fin K), S.card = K / 32 + 1 ∧ B < (rows S).card by
    obtain ⟨S, len, h⟩ := hit
    obtain ⟨J, sub, size, Γ, good, shat, pin⟩ :=
      exists_shattered_pinned (rows S) S s (by rw [len]; exact h)
    exact ⟨S, len, J, sub, size, Γ, shat, fun r hr => (mem_filter.mp (good hr)).2, pin⟩
  by_contra! few
  have count (S : Finset (Fin K)) (hs : K / 32 < S.card) : (rows S).card ≤ B := by
    obtain ⟨T, sub, size⟩ := exists_subset_card_eq (show K / 32 + 1 ≤ S.card from hs)
    refine (card_le_card ?_).trans (few T size)
    intro r hr
    obtain ⟨_, pos, shat⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_univ _, pos, fun pat => ?_⟩
    obtain ⟨v, hv, eq⟩ := shat pat
    exact ⟨v, hv, fun i hi => eq i (sub hi)⟩
  have bill (S : Finset (Fin K)) : ∑ r ∈ rows S, μ r ≤
      (if S.card ≤ K / 32 then ∑ r, μ r else 0) + B * U := by
    split
    · exact (sum_le_sum_of_subset (subset_univ _)).trans (Nat.le_add_right _ _)
    · rw [zero_add]
      calc
        _ ≤ ∑ _r ∈ rows S, U := sum_le_sum fun r _ => cap r
        _ = (rows S).card * U := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (count S (by omega))
  have program (r : Fin K → Bool) : μ r * (F r).card ≤
      ∑ S : Finset (Fin K), (if r ∈ rows S then μ r else 0) * 15 ^ (K - S.card) := by
    by_cases pos : 0 < μ r
    · have h := card_le_weighted_shattered (F r) (by simp)
      rw [Fintype.card_fin, show 16 - 1 = (15 : ℕ) by decide] at h
      apply (Nat.mul_le_mul_left (μ r) h).trans
      rw [mul_sum, sum_filter]
      exact le_of_eq (sum_congr rfl fun S _ => by simp [rows, pos, ite_mul])
    · simp [Nat.eq_zero_of_not_pos pos]
  apply rich.not_ge
  refine (sum_le_sum (s := univ) fun r _ => program r).trans ?_
  rw [sum_comm]
  simp only [← sum_mul, ← sum_filter, filter_mem_eq_inter, univ_inter]
  refine (sum_le_sum (s := univ) fun S _ => Nat.mul_le_mul_right (15 ^ (K - S.card))
    (bill S)).trans ?_
  simp only [add_mul, sum_add_distrib, ite_mul, zero_mul, ← sum_filter, ← mul_sum,
    sauer_total, B, le_refl]

#print axioms diagonal_release
end DepthThree
