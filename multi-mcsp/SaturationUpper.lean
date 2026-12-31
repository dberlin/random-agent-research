module

public import SaturationCharges

@[expose] public section
noncomputable section
namespace Multi.OrderedFamily.Saturation
open Finset Classical Filter Lookup OrderReversal

abbrev ScalarBits (B : ℕ) := Input (CodeBit (vertices B)) (columns B)

def selector (B : ℕ) (v : Naming B) (x : Instance B) : Table (ScalarBits B) :=
  address (binaryTag (columns B)) (orderedColumns v x)

theorem selector_arity :
    ∀ᶠ B in atTop, Fintype.card (ScalarBits B) + 1 ≤ columns B := by
  filter_upwards [eventually_gt_atTop 0,negligible 1 zero_lt_one] with B hb sm
  have small : digits B + 1 ≤ B := by norm_num at sm; exact_mod_cast sm
  have m := (volume hb).2.2.2.1
  have b := block_lower hb
  have c : 0 < shore B := lt_of_lt_of_le (by positivity) (volume hb).1
  have low := (Nat.le_mul_of_pos_left (blocks B) c).trans m
  obtain ⟨_,_,nc,mc⟩ := scales hb
  have nv := Nat.log_le_clog 2 (vertices B)
  rw [Fintype.card_sum,card_codeBit,Fintype.card_fin]
  omega

/-- Theorem 9 saturation from above: for each tolerance a single cutoff
    works for every labelling, neighbour choice and permutation. The selector
    uses exactly ceil(log₂ m) address bits. Its sections recover the order,
    and the scalar cost and joint upper budget are charged separately. -/
theorem shortest_selector {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in atTop, Fintype.card (ScalarBits B) + 1 ≤ columns B ∧
      (price (columns B) (vertices B):ℝ) ≤ (2+ε)*columns B ∧
      (shore B:ℝ) ≤ ε*columns B ∧
      ∀ v : Naming B, Function.Injective (selector B v) ∧ ∀ x : Instance B,
        Fits {selector B v x} (price (columns B) (vertices B)) ∧
        Fits (univ.image (orderedColumns v x)) (columns B + shore B) ∧
        ∀ s, Fits (univ.image (orderedColumns v x)) s → columns B ≤ s := by
  filter_upwards [selector_arity,table_bound (half_pos hε),eventual_charges (half_pos hε),
      eventually_gt_atTop 0] with B arity table cost hb
  refine ⟨arity,?_,?_,fun v => ⟨selector_injective v,fun x =>
    ⟨ordered_selector v x (show 0 < columns B by omega) table.1,joint hb v x⟩⟩⟩
  · change ((lookupPrice (columns B) (vertices B) + extra B : ℕ):ℝ) ≤ _
    rw [Nat.cast_add]
    exact (add_le_add table.2 cost.1).trans_eq (by ring)
  · exact cost.2.trans (mul_le_mul_of_nonneg_right (half_le_self hε.le) (by positivity))

end Multi.OrderedFamily.Saturation
