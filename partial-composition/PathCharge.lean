module
public import LinearDyadic

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- One seed, then the slot, pattern and one within-half symbol at each stage. -/
def pathBits (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | t :: l => pathBits N l + (weightBits (bits N) l + (groups N - labels N)) + (2*t+23)

private theorem slot_charge {N : ℕ} {l : List ℕ} (fit : Fits N l) :
    weightBits (bits N) l ≤ 3 * budget N + 27 := by
  cases l with
  | nil => rw [weightBits]; omega
  | cons t l =>
    have ht := fit.tail.2
    unfold Fits at fit
    rw [weightBits]
    omega

theorem edge_charge {N t : ℕ} {l : List ℕ} (large : 16 ≤ depth N) (fit : Fits N (t::l)) :
    weightBits (bits N) l + (groups N - labels N) + (2*t+23) ≤ 2064 * Nat.log 2 N := by
  have log_lb : 16 ≤ Nat.log 2 N := large.trans (Nat.log_le_self 2 _)
  have group_le : groups N ≤ Nat.log 2 N * 2048 := by
    calc
      _ ≤ 2^(depth N + 11) := Nat.pow_le_pow_right (by decide) (bits_bound N)
      _ = 2^depth N * 2048 := by rw [pow_add]; rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_log_le_self 2 (by omega))
  obtain ⟨rest, ht⟩ := fit.tail
  have slot := slot_charge rest
  unfold budget at ht slot
  omega

theorem pathBits_bound {N : ℕ} (large : 16 ≤ depth N) :
    pathBits N (plan N) ≤ 1 + (1+4*(depth N+1)) * (2064 * Nat.log 2 N) := by
  have bound (l : List ℕ) (fit : Fits N l) :
      pathBits N l ≤ 1 + l.length * (2064 * Nat.log 2 N) := by
    induction l with
    | nil => simp [pathBits]
    | cons t l ih =>
      have old := ih fit.tail.1
      have cost := edge_charge large fit
      rw [pathBits, List.length_cons, Nat.succ_mul l.length]
      omega
  obtain ⟨_, len, _, _, _, total, _⟩ := plan_spec large
  exact (bound _ total.le).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ len) _)

#check pathBits
#print axioms pathBits
#check edge_charge
#print axioms edge_charge
#check pathBits_bound
#print axioms pathBits_bound
end PartialComposition.Secret.Linear
