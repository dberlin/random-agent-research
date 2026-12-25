module

public import WindowFiber
public import WindowTail

@[expose] public section
namespace AdaptiveMCSP
open Finset

/-- A single string controls the bias of every nonzero window parity. -/
theorem exists_window_bias {X R q : ℕ} (hq : 1 ≤ q) (hX : 2 * q ^ 2 * (R + 1) ≤ X) :
    ∃ b : Fin (X + R) → Bool, ∀ v : Fin R → Bool, (∃ i, v i = true) →
      (q : ℤ) * |∑ x : Fin X, sign (windowParity b v x)| ≤ X := by
  classical
  let V : Finset (Fin R → Bool) := {v | ∃ i, v i = true}
  let B : Finset (Fin X → Bool) := {y | (X : ℤ) < q * |∑ x, sign (y x)|}
  let fiber (v : Fin R → Bool) (y : Fin X → Bool) :=
    univ.filter fun b : Fin (X + R) → Bool => windowParity b v = y
  let bad := V.biUnion fun v => B.biUnion (fiber v)
  have hV : V.card ≤ 2 ^ R := by simpa using card_le_univ V
  have hbad : bad.card < (univ : Finset (Fin (X + R) → Bool)).card := by
    calc
      _ ≤ ∑ v ∈ V, (B.biUnion (fiber v)).card := card_biUnion_le
      _ ≤ ∑ _v ∈ V, B.card * 2 ^ R := by
        refine sum_le_sum fun v hv => ?_
        calc
          _ ≤ ∑ y ∈ B, (fiber v y).card := card_biUnion_le
          _ = _ := by simp [fiber, windowFiber_card v (mem_filter.mp hv).2]
      _ = V.card * (B.card * 2 ^ R) := by simp
      _ ≤ 2 ^ R * (B.card * 2 ^ R) := Nat.mul_le_mul_right _ hV
      _ < 2 ^ R * 2 ^ X := Nat.mul_lt_mul_of_pos_left (window_tail hq hX) (by positivity)
      _ = _ := by simp [pow_add, mul_comm]
  obtain ⟨b, _, hb⟩ := exists_mem_notMem_of_card_lt_card hbad
  refine ⟨b, fun v hv => le_of_not_gt fun h => hb ?_⟩
  exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩,
    mem_biUnion.mpr ⟨windowParity b v, mem_filter.mpr ⟨mem_univ _, h⟩,
      mem_filter.mpr ⟨mem_univ _, rfl⟩⟩⟩

#check exists_window_bias
#print axioms exists_window_bias

end AdaptiveMCSP
