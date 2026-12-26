module
public import Mathlib.Data.Nat.Log

@[expose] public section
namespace QuantumSpaceGap
namespace Ruler

inductive Symbol where
  | digit (b : Bool)
  | sep
  | pad
  deriving DecidableEq

/-- Most significant bit first, with a single zero for zero. -/
def width (k : ℕ) := k.log2 + 1

def bits (k : ℕ) : List Bool := ((List.range (width k)).map k.testBit).reverse

@[simp] theorem bits_length (k : ℕ) : (bits k).length = width k := by
  simp [bits]

theorem bits_zero : bits 0 = [false] := by decide

theorem bits_head {k : ℕ} (hk : k ≠ 0) : (bits k).head? = some true := by
  simp [bits, width, List.range_succ, Nat.testBit_log2 hk]

/-- Read from the right of the segment, supplying zero past its left edge. -/
def low (b : List Bool) (i : ℕ) : Bool := b.reverse[i]?.getD false

@[simp] theorem low_bits (k i : ℕ) : low (bits k) i = k.testBit i := by
  by_cases h : i < width k
  · simp [low, bits, List.getElem?_range h]
  · have h' : k < 2^i := lt_of_lt_of_le Nat.lt_log2_self
      (Nat.pow_le_pow_right (by decide) (le_of_not_gt h))
    rw [Nat.testBit_lt_two_pow h']
    rw [low, List.getElem?_eq_none (by simpa using le_of_not_gt h)]
    rfl

/-- The unpadded upper track through the block for `k`. -/
def blocks : ℕ → List Symbol
  | 0 => (bits 0).map Symbol.digit
  | k + 1 => blocks k ++ Symbol.sep :: (bits (k+1)).map Symbol.digit

def word (k a : ℕ) : List Symbol := blocks k ++ List.replicate a Symbol.pad

def Valid (w : List Symbol) : Prop :=
  ∃ k a : ℕ, 1 ≤ k ∧ a ≤ width k + 1 ∧ w = word k a

@[simp] theorem word_length (k a : ℕ) : (word k a).length = (blocks k).length + a := by
  simp [word]

/-- Width changes exactly when the new block is a power of two. -/
theorem width_step (k : ℕ) :
    width (k+1) = if k+1 = 2^width k then width k + 1 else width k := by
  split
  next h => rw [h]; exact congrArg (· + 1) Nat.log2_two_pow
  next h =>
    have ub : k < 2^width k := Nat.lt_log2_self
    have lb : 2^k.log2 ≤ k+1 := by
      by_cases e : k = 0
      · subst k; decide
      · exact (Nat.log2_self_le e).trans (Nat.le_succ k)
    exact congrArg (· + 1) ((Nat.log2_eq_iff (Nat.succ_ne_zero k)).mpr ⟨lb,
      show k+1 < 2^width k by omega⟩)

theorem blocks_step (k : ℕ) :
    (blocks (k+1)).length = (blocks k).length + (width (k+1) + 1) := by
  simp [blocks]

/-- The additive form keeps the power-of-two correction exact in `ℕ`. -/
theorem blocks_length (k : ℕ) :
    (blocks k).length + 2^width k = (k+1)*(width k+1) + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [blocks_step, width_step]
    split
    next h =>
      rw [Nat.pow_succ]
      rw [Nat.add_mul (k+1) 1, Nat.mul_add (k+1) (width k+1) 1]
      omega
    next =>
      rw [Nat.add_mul (k+1) 1]
      omega

theorem length_formula (k a : ℕ) :
    (word k a).length = (k+1)*(width k+1) - 2^width k + 1 + a := by
  have pos : 0 < (blocks k).length := by
    cases k with
    | zero => decide
    | succ k => rw [blocks_step]; omega
  rw [word_length]
  have := blocks_length k
  omega

/-- Choose the last unpadded prefix fitting into `n`. -/
theorem bracket (n : ℕ) (hn : 3 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ (blocks k).length ≤ n ∧ n < (blocks (k+1)).length := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨1, by decide, by decide, by decide⟩
  | succ n _ ih =>
    obtain ⟨k, hk, h, h'⟩ := ih
    by_cases e : n+1 < (blocks (k+1)).length
    · exact ⟨k, hk, by omega, e⟩
    · exact ⟨k+1, by omega, by omega, by rw [blocks_step (k+1)]; omega⟩

theorem exists_word (n : ℕ) (hn : 3 ≤ n) :
    ∃ k a : ℕ, 1 ≤ k ∧ a ≤ width k + 1 ∧ (word k a).length = n := by
  obtain ⟨k, hk, h, h'⟩ := bracket n hn
  rw [blocks_step, width_step] at h'
  exact ⟨k, n - (blocks k).length, hk, by split at h' <;> omega, by rw [word_length]; omega⟩

theorem exists_valid (n : ℕ) (hn : 3 ≤ n) :
    ∃ w : List Symbol, Valid w ∧ w.length = n := by
  obtain ⟨k, a, hk, ha, h⟩ := exists_word n hn
  exact ⟨word k a, ⟨k, a, hk, ha, rfl⟩, h⟩

/-- A single column, before emitting the low bit and halving. The one
subtraction implements the `-2^m` term in the length formula. -/
def column (b : List Bool) (i c : ℕ) : ℕ :=
  c + (b.length+1)*(low b i).toNat - (if i = b.length then 1 else 0)

def carry (b : List Bool) (a : ℕ) : ℕ → ℕ
  | 0 => b.length + 2 + a
  | i+1 => column b i (carry b a i) / 2

def emit (b : List Bool) (a i : ℕ) : Bool := decide (column b i (carry b a i) % 2 = 1)

theorem carry_bound (b : List Bool) {a : ℕ} (ha : a ≤ b.length+1) (i : ℕ) :
    carry b a i ≤ 2*b.length + 3 := by
  induction i with
  | zero => rw [carry]; omega
  | succ i ih =>
    have h := Nat.mul_le_mul_left (b.length+1) (Bool.toNat_le (low b i))
    rw [carry, column]
    omega

private theorem split_bit (n i : ℕ) :
    n / 2^i = (n.testBit i).toNat + 2*(n / 2^(i+1)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  by_cases h : n / 2^i % 2 = 1 <;> simp only [h, decide_true, decide_false,
    Bool.toNat_true, Bool.toNat_false] <;> omega

/-- Separate the low digits of the still-unread input and the correction.
At column `m` the input quotient vanishes, so the carry covers the subtraction. -/
private theorem column_balance (k a i : ℕ)
    (h : (word k a).length / 2^i + 2^width k / 2^i =
      carry (bits k) a i + (width k+1)*(k / 2^i)) :
    (word k a).length / 2^i + 2*(2^width k / 2^(i+1)) =
      column (bits k) i (carry (bits k) a i) + 2*((width k+1)*(k / 2^(i+1))) := by
  rw [split_bit k i, Nat.mul_add, Nat.mul_left_comm (width k+1) 2,
    split_bit (2^width k) i, Nat.testBit_two_pow] at h
  rw [column, bits_length, low_bits]
  by_cases e : i = width k
  · subst i
    have hz : k / 2^(width k+1) = 0 := Nat.div_eq_of_lt
      (lt_trans (show k < 2^width k from Nat.lt_log2_self)
        (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
    simp only [hz, Nat.mul_zero, Nat.add_zero, decide_true, Bool.toNat_true, ite_true] at h ⊢
    rw [← h, Nat.add_comm 1, ← Nat.add_assoc, Nat.add_sub_cancel]
  · simp only [Ne.symm e, decide_false, Bool.toNat_false, e, ite_false] at h ⊢
    omega

/-- After dropping `i` low bits, the unprocessed value is the carry plus
`(m+1)` times the unread input, less the remaining correction. -/
theorem carry_invariant (k a i : ℕ) :
    (word k a).length / 2^i + 2^width k / 2^i =
      carry (bits k) a i + (width k+1)*(k / 2^i) := by
  induction i with
  | zero =>
    rw [carry, bits_length, word_length, Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.div_one]
    have h := blocks_length k
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k] at h
    omega
  | succ i ih =>
    have h := column_balance k a i ih
    rw [carry]
    have hn : (word k a).length / 2^(i+1) = (word k a).length / 2^i / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    omega

theorem emit_eq (k a i : ℕ) : emit (bits k) a i = (word k a).length.testBit i := by
  have h := column_balance k a i (carry_invariant k a i)
  have hm := congrArg (· % 2) h
  simp only [Nat.add_mul_mod_self_left] at hm
  rw [emit, Nat.testBit_eq_decide_div_mod_eq, hm]

/-- A linear-in-width scan suffices, including the flush. -/
theorem scan_bound (k : ℕ) {a : ℕ} (ha : a ≤ width k+1) :
    (word k a).length < 2^(width k + width k + 1) := by
  have hk : k+1 ≤ 2^width k := Nat.lt_log2_self
  have hm : width k+1 ≤ 2^width k := Nat.lt_two_pow_self
  have hp := Nat.mul_le_mul hk hm
  have h := blocks_length k
  have h2 : 1 < 2^(width k + width k) := by
    have : 0 < width k := Nat.succ_pos _
    exact Nat.pow_lt_pow_right (a := 2) (m := 0) (by decide) (by omega)
  rw [word_length, Nat.pow_succ, Nat.pow_add]
  rw [Nat.pow_add] at h2
  omega

theorem flushed (k : ℕ) {a i : ℕ} (ha : a ≤ width k+1) (hi : width k + width k < i) :
    carry (bits k) a i = 0 := by
  have h := carry_invariant k a i
  have hn := lt_of_lt_of_le (scan_bound k ha) (Nat.pow_le_pow_right (by decide) hi)
  have hp : 2^width k < 2^i := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [Nat.div_eq_of_lt hn, Nat.div_eq_of_lt hp] at h
  omega

/-- Mathematical output of a bounded scan, stripping high zeroes. -/
def reconstruct (b : List Bool) (a : ℕ) : List Bool :=
  (((List.range (b.length + b.length + 1)).map (emit b a)).reverse).dropWhile (!·)

private theorem strip_zeroes {n : ℕ} (hn : n ≠ 0) (r : ℕ) (hr : width n ≤ r) :
    (((List.range r).map n.testBit).reverse).dropWhile (!·) = bits n := by
  induction r, hr using Nat.le_induction with
  | base => simp [bits, width, List.range_succ, Nat.testBit_log2 hn]
  | succ r hr ih =>
    have h : n < 2^r := lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) hr)
    simp [List.range_succ, Nat.testBit_lt_two_pow h, ih]

theorem reconstruct_eq (k : ℕ) {a : ℕ} (ha : a ≤ width k+1) :
    reconstruct (bits k) a = bits (word k a).length := by
  have hn : (word k a).length ≠ 0 := by
    rw [word_length]
    cases k with
    | zero => simp [blocks, bits_zero]
    | succ k => rw [blocks_step]; omega
  rw [reconstruct, bits_length, funext (emit_eq k a)]
  exact strip_zeroes hn _ ((Nat.log2_lt hn).mpr (scan_bound k ha))

end Ruler
end QuantumSpaceGap
