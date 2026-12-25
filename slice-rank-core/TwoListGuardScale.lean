module

public import TwoListGuard
public import JointExponent
public import Mathlib.Data.Nat.Sqrt

@[expose] public section
namespace SliceCore.Block.Joint.TwoList
open Classical Finset

/-- The two initial sides have length k²; all subsequent distinguished sides
have one additional letter. The increment is twice the paper's exponent. -/
def points (k n : ℕ) := ∏ i ∈ range n, (k ^ increment i + if i < 2 then 0 else 1)

theorem points_lower (k n : ℕ) : k ^ twicePower n ≤ points k n := by
  rw [power_sum,← prod_pow_eq_pow_sum]
  exact prod_le_prod fun _ _ => Nat.le_add_right _ _

def scale (q K : ℕ) := Nat.sqrt ((q-1)/K)

/-- Explicit threshold and constant, so no asymptotic rounding assumption. -/
theorem scale_bounds {q K : ℕ} (pos : 0 < K) (large : K < q) :
    K * scale q K ^ 2 < q ∧ q ≤ (4*K) * scale q K ^ 2 := by
  let k := scale q K
  have hi : k^2 ≤ (q-1)/K := by rw [pow_two]; exact Nat.sqrt_le _
  have lo : (q-1)/K < (k+1)^2 := Nat.lt_succ_sqrt' _
  have one : 1 ≤ (q-1)/K := (Nat.le_div_iff_mul_le pos).mpr (by simp; omega)
  have kpos : 1 ≤ k := by
    by_contra! h
    rw [show k = 0 by omega] at lo
    simp at lo
    omega
  constructor
  · have h := (Nat.le_div_iff_mul_le pos).mp hi
    rw [mul_comm] at h
    change K * k ^ 2 < q
    omega
  · calc
      q ≤ (k+1)^2 * K := by have := (Nat.div_lt_iff_lt_mul pos).mp lo; omega
      _ ≤ (2*k)^2 * K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = (4*K) * k^2 := by rw [mul_pow]; ring

theorem scale_output {s N w n q K : ℕ} (pos : 0 < K) (large : K < q)
    (enough : points (scale q K) n ≤ N) (retained : s*N ≤ w) :
    s^2 * q ^ twicePower n ≤ (4*K) ^ twicePower n * w^2 := by
  have h := Nat.pow_le_pow_left (scale_bounds pos large).2 (twicePower n)
  rw [mul_pow,← pow_mul,mul_comm 2, pow_mul] at h
  have h' := (Nat.mul_le_mul_left s ((points_lower _ _).trans enough)).trans retained
  calc
    _ ≤ s^2 * ((4*K) ^ twicePower n * (scale q K ^ twicePower n)^2) := Nat.mul_le_mul_left _ h
    _ = (4*K) ^ twicePower n * (s * scale q K ^ twicePower n)^2 := by rw [mul_pow s,mul_left_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h' _)

namespace Layout
variable {I F J D : Type} {X : I → Type} [Field F] {a b c o : I}
  [Fintype I] [∀ i, Fintype (X i)] [∀ i, Nonempty (X i)] [Nonempty J] [Fintype D]
  (M : Layout X J D a b c o) {q K n : ℕ}

omit [Fintype I] [∀ i, Nonempty (X i)] [Nonempty J] in
theorem short (pos : 0 < K) (large : K < q) (cost : Fintype.card M.Slot ≤ K * scale q K ^ 2) :
    Fintype.card (PairSlot X a b) < q ∧ Fintype.card M.Slot < q := by
  have h := cost.trans_lt (scale_bounds pos large).1
  exact ⟨lt_of_le_of_lt (by simp [Slot]) h,h⟩

/-- Theorem 22's finite squared-power normalization on both actual lists. -/
theorem scaled_two [Fintype J] (pos : 0 < K) (large : K < q)
    (groups : X o ≃ J × Fin (points (scale q K) n))
    (cost : Fintype.card M.Slot ≤ K * scale q K ^ 2)
    (sep : ∀ d, (M.sector d).Separates F M.star) (S : ∀ i, Finset (X i))
    (first : ∀ j, Extends S (M.data F j) (patterns (pair X M.ab)))
    (second : ∀ j, Extends S (M.data F j) (patterns M.second)) :
    (Fintype.card (PairSlot X a b) < q ∧ Fintype.card M.Slot < q) ∧ (∀ i, S i = univ) ∧
      Fintype.card J ^ 2 * q ^ twicePower n ≤ (4*K) ^ twicePower n * (S o).card^2 :=
  ⟨M.short pos large cost,M.two_lists sep S first second,
    scale_output pos large le_rfl (M.output groups sep S first second).ge⟩

/-- The common-list loss is a factor of two in the side, not in its exponent. -/
theorem scaled_one [Fintype J] (pos : 0 < K) (large : K < q)
    (groups : X o ≃ J × Fin (points (scale q K) n))
    (cost : Fintype.card M.Slot ≤ K * scale q K ^ 2)
    (sep : ∀ d, (M.sector d).Separates F M.star)
    (wide : ∀ i, i ≠ a → i ≠ b → Fintype.card M.Slot + 1 ≤ Fintype.card (X i))
    (S : ∀ i, Finset (Pad X (Fintype.card M.Slot) i))
    (ext : ∀ j, Extends S (attach (M.data F) (Fintype.card M.Slot) j) (patterns M.second)) :
    Fintype.card M.Slot < q ∧ (∀ i, S i = univ) ∧
      Fintype.card (Option J)^2 * q ^ twicePower n ≤ (4*K) ^ twicePower n * (2 * (S o).card)^2 :=
  ⟨(M.short pos large cost).2,M.one_list sep wide S ext,
    scale_output pos large le_rfl (M.guarded_output groups sep wide S ext).2⟩

#check points_lower
#print axioms points_lower
#check scale_bounds
#print axioms scale_bounds
#check scaled_two
#print axioms scaled_two
#check scaled_one
#print axioms scaled_one
end Layout
end SliceCore.Block.Joint.TwoList
