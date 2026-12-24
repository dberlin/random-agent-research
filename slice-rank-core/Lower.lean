module

public import Covers
public import Guards
import Mathlib.Tactic.Ring

@[expose] public section
namespace SliceCore

/-- One tensor simultaneously witnesses both lower bounds. -/
def Hard (F : Type) [Field F] (r k b : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (G : Support (Fin (r+1)) V),
    HasRank (G.table F) k ∧
    b ≤ Module.finrank F (common (G.table F) k (Fin.last r)) ∧
    ∀ S : Fin (r+1) → Finset V, HasRank ((G.box S).table F) k → b ≤ (S (Fin.last r)).card

variable (F : Type) [Field F]

theorem hard_family (r n p : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) :
    Hard F r (r * (2*n-1) + 1 + p) (n ^ r) := by
  obtain ⟨V, inst, G, S, ord, bound, crit, lower⟩ := guarded_support r n p hr hn
  have hs : 0 < S.card := (Nat.pow_pos hn).trans_le bound
  let _ : Nonempty ↥S := (Finset.card_pos.mp hs).to_subtype
  obtain ⟨rank, dim, box⟩ := Support.sharp_of_critical F ord lower (fun t : S => (t : V))
    Subtype.val_injective (Fin.last r) (fun t => (crit t t.property).1)
    (fun t => (crit t t.property).2)
  have b : n ^ r ≤ Fintype.card ↥S := by simpa using bound
  exact ⟨V, inst, G, rank, b.trans dim, fun P hp => b.trans (box P hp)⟩

/-- Every order at least three, every rank at least the order, every field. -/
theorem lower (r k : ℕ) (hr : 2 ≤ r) (hk : r+1 ≤ k) :
    Hard F r k (((k+r-1)/(2*r)) ^ r) := by
  let n := (k+r-1)/(2*r)
  have hn : 1 ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mpr (by omega)
  have mul : n * (2*r) ≤ k+r-1 := (Nat.le_div_iff_mul_le (by omega : 0 < 2*r)).mp le_rfl
  have key : r * (2*n-1) + 1 ≤ k := by
    have eq : r * (2*n-1) + r = n * (2*r) := by
      calc
        _ = r * (2*n-1+1) := by rw [Nat.mul_add, Nat.mul_one]
        _ = r * (2*n) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*n)]
        _ = _ := by ring
    omega
  have H := hard_family F r n (k - (r * (2*n-1) + 1)) hr hn
  rw [Nat.add_sub_of_le key] at H
  exact H

/-- No linear upper bound works even for a single fixed order and field. -/
theorem no_linear (r C : ℕ) (hr : 2 ≤ r) :
    ∃ k b, 0 < k ∧ C * k < b ∧ Hard F r k b := by
  let n := C * (2*r) + 1
  have hn : 1 ≤ n := Nat.succ_pos _
  have hk : r * (2*n-1) + 1 ≤ 2*r*n := by
    have eq : r * (2*n-1) + r = 2*r*n := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ 2*n)]
      ring
    omega
  refine ⟨r * (2*n-1) + 1, n ^ r, Nat.succ_pos _, ?_, hard_family F r n 0 hr hn⟩
  calc
    _ ≤ C * (2*r*n) := Nat.mul_le_mul_left C hk
    _ = C * (2*r) * n := (Nat.mul_assoc _ _ _).symm
    _ < n * n := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) hn
    _ = n ^ 2 := (sq n).symm
    _ ≤ n ^ r := Nat.pow_le_pow_right hn hr

#print axioms lower
#print axioms no_linear
end SliceCore
