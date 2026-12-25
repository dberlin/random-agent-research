module
public import LinearCapacity

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear
open scoped Classical

variable {N : ℕ}

theorem pattern_bound (large : 16 ≤ depth N) : 2^groups N ≤ N^2048 := by
  have nz : Nat.log 2 N ≠ 0 := by
    intro h
    simp [depth, h] at large
  have n : N ≠ 0 := by have := base_size large; omega
  have k : groups N ≤ Nat.log 2 N * 2048 := by
    calc
      _ ≤ 2^(depth N + 11) := Nat.pow_le_pow_right (by decide) (bits_bound N)
      _ = 2^depth N * 2048 := by rw [pow_add]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 nz)
  generalize 2048 = e at k ⊢
  calc
    _ ≤ 2^(Nat.log 2 N * e) := Nat.pow_le_pow_right (by decide) k
    _ = (2^Nat.log 2 N)^e := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 n) e

theorem circuit_width {N t : ℕ} {l : List ℕ} (large : 16 ≤ depth N) (h : Fits N (t :: l))
    (chain : (t :: l).IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    weight (bits N) l * (groups N * 2) ≤ N^2054 ∧
    weight (bits N) l * 2^groups N ≤ N^2054 ∧ inputs N l ≤ N^2054 := by
  have n : 0 < N := by have := base_size large; omega
  have g : groups N * 2 ≤ N := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (by decide : 2 ≤ 2^51)).trans (scale large).1
  have width : ∀ m : ℕ, m ≤ N^2048 → weight (bits N) l * m ≤ N^2054 := by
    intro m hm
    rw [show (2054 : ℕ) = 6 + 2048 by decide, pow_add]
    exact Nat.mul_le_mul (slots_bound large h.tail.1) hm
  refine ⟨width _ ?_, width _ (pattern_bound large), ?_⟩
  · have pos : 0 < (2048 : ℕ) := by decide
    generalize 2048 = e at pos ⊢
    exact g.trans (Nat.le_self_pow pos.ne' N)
  · have le : 6 ≤ (2054 : ℕ) := by decide
    generalize 2054 = e at le ⊢
    exact (input_bound large h.tail.1 (List.isChain_cons.mp chain).2).trans
      (Nat.pow_le_pow_right n le)

#check pattern_bound
#print axioms pattern_bound
#check circuit_width
#print axioms circuit_width
end PartialComposition.Secret.Linear
end
