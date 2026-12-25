module

public import PrimaryRecursion
public import AuxiliaryPencil

@[expose] public section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

/-- The two-sector induction. The output axis is unused at every stage,
including the last step, so the linking generator always defines a proper cut. -/
theorem all_prefixes {n k : ℕ} (hk : 2 ≤ k) (m : ℕ) (hm : 2 ≤ m) (hn : m ≤ n) :
    Nonempty (Prefix (I := Axis n) Fin.val k (4^m) m) := by
  induction m, hm using Nat.le_induction with
  | base => exact prefix_base hn hk
  | succ m hm ih =>
    obtain ⟨old⟩ := ih (by omega)
    obtain ⟨w,J,l,c,pos,width,cost,sub,early,aux⟩ := AuxPencil.auxiliary hm (show m ≤ n by omega) hk
    exact prefix_next hm hn hk old w J c pos width cost sub early aux

/-- Theorem 22. Each positive group count s gives the two-list instance
with s tensors and the common-list instance with s+1 tensors. Neither
constant depends on s, q or the field. `twicePower n` is twice p_n. -/
theorem extension_lower (n : ℕ) (hn : 3 ≤ n) :
    ∃ K q₀ : ℕ, 0 < K ∧ ∀ q ≥ q₀, ∀ s : ℕ, 0 < s → Forcing n q s K := by
  have pos : 0 < 4^n := by positivity
  have systems (k : ℕ) (hk : 2 ≤ k) (d : Late n) :
      Nonempty (Prefix (I := Axis n) Fin.val k (4^n) d.val.val) := by
    have hi : d.val.val ≤ n := Nat.le_of_lt_succ d.val.isLt
    obtain ⟨p⟩ := all_prefixes hk _ ((by decide : 2 ≤ 3).trans d.property) hi
    exact p.enlarge (Nat.pow_le_pow_right (by decide) hi)
  obtain ⟨q₀,h⟩ := forcing_of_prefixes hn pos systems
  exact ⟨_,q₀,listFactor_pos pos,h⟩

#check all_prefixes
#print axioms all_prefixes
#check extension_lower
#print axioms extension_lower
end SliceCore.Block.Joint.TwoList
