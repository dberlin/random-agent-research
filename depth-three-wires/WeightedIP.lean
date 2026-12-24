import Rectangle

namespace DepthThree

/-- After summing over `x`, only pairs agreeing on `S` contribute. Bound the
second weight by `V` within each such fiber and sum the first weight exactly. -/
private lemma weighted_label_energy {k q V B : ℕ} (S : Finset (Fin k))
    (v : (Fin k → Fin q → Bool) → ℕ) (hv : ∀ y, v y ≤ V) (hB : ∑ y, v y = B) :
    ∑ x : Fin k → Fin q → Bool, (∑ y, (v y : ℤ) * chi S (label x y)) ^ 2 ≤
      (B : ℤ) * V * (2 ^ (q * (k - S.card)) * 2 ^ (q * k)) := by
  classical
  conv_rhs => rw [← hB, Nat.cast_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro y _
  rw [Finset.sum_comm]
  refine le_trans (b := ∑ z : Fin k → Fin q → Bool, (v y : ℤ) * V *
    (if ∀ i ∈ S, y i = z i then (2 : ℤ) ^ (q * k) else 0)) ?_ ?_
  · apply Finset.sum_le_sum
    intro z _
    simp only [mul_mul_mul_comm (v y : ℤ) _ (v z : ℤ)]
    rw [← Finset.mul_sum, sum_chi_label]
    apply mul_le_mul_of_nonneg_right
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hv z) (by positivity)
    · split <;> positivity
  · rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, card_agree, nsmul_eq_mul]
    push_cast
    exact le_rfl

/-- Weighted Lindsey bound for the character of a block inner product.
The squared form allows every block width, including odd widths. -/
theorem weighted_lindsey {k q U V A B : ℕ} (S : Finset (Fin k))
    (u v : (Fin k → Fin q → Bool) → ℕ)
    (hu : ∀ x, u x ≤ U) (hv : ∀ y, v y ≤ V)
    (hA : ∑ x, u x = A) (hB : ∑ y, v y = B) :
    (2 : ℤ) ^ (S.card * q) * (∑ x, ∑ y, (u x : ℤ) * v y * chi S (label x y)) ^ 2 ≤
      ((2 : ℤ) ^ (k * q)) ^ 2 * U * V * A * B := by
  let F := fun x : Fin k → Fin q → Bool => ∑ y, (v y : ℤ) * chi S (label x y)
  have hu₂ : ∑ x, (u x : ℤ) ^ 2 ≤ (U : ℤ) * A := by
    rw [← hA, Nat.cast_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hu x) (by positivity)
  have hSk : S.card ≤ k := by simpa using Finset.card_le_univ S
  have hp : (2 : ℤ) ^ (S.card * q) * 2 ^ (q * (k - S.card)) = 2 ^ (q * k) := by
    rw [← pow_add, Nat.mul_comm S.card q, ← Nat.mul_add, Nat.add_sub_of_le hSk]
  calc
    _ = (2 : ℤ) ^ (S.card * q) * (∑ x, (u x : ℤ) * F x) ^ 2 := by
      simp only [F, Finset.mul_sum, mul_assoc]
    _ ≤ (2 : ℤ) ^ (S.card * q) * ((U : ℤ) * A *
        ((B : ℤ) * V * (2 ^ (q * (k - S.card)) * 2 ^ (q * k)))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun x => (u x : ℤ)) F).trans ?_
      exact mul_le_mul hu₂ (weighted_label_energy S v hv hB)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by
      rw [Nat.mul_comm k q, ← hp]
      ring

#print axioms weighted_lindsey

end DepthThree
