module
public import RankCompact

@[expose] public section
namespace PartialComposition.Secret.Linear.LocalRead
variable {N : ℕ}

/-- Accumulate one row of `m` columns. The counter charges one AND and one XOR
    per column, even when the input bit or the column bit is zero. -/
def rowAcc (c : ℕ → ℕ) (j x : ℕ) (start : Bool × ℕ) : ℕ → Bool × ℕ
  | 0 => start
  | m+1 =>
    let a := rowAcc c j x start m
    (a.1 ^^ (x.testBit m && (c m).testBit j), a.2 + 1)

/-- The first `m` input wires suffice, regardless of higher bits in `x`. -/
theorem rowAcc_spec (c : ℕ → ℕ) (j x : ℕ) (start : Bool × ℕ) {m k : ℕ} (h : m ≤ k) :
    rowAcc c j x start m =
      (start.1 ^^ (applyColumns c m (x % 2^k)).testBit j, start.2 + m) := by
  induction m with
  | zero => simp [rowAcc, applyColumns]
  | succ m ih =>
    rw [rowAcc, ih (Nat.le_of_succ_le h), applyColumns, Nat.testBit_xor,
      Nat.testBit_mod_two_pow]
    have lt : m < k := h
    cases x.testBit m <;> simp [lt, Nat.add_assoc]

/-- Start the label row at false and continue with the rank columns in the
    same accumulator, without an extra XOR to join the two blocks. -/
def rowBit (T : OrderedFiber.Table N) (j : Group N) (old rank : ℕ) : Bool × ℕ :=
  let a := rowAcc (OrderedFiber.column T.label) j.val old (false, 0) (labels N)
  rowAcc (OrderedFiber.column T.rank) j.val rank a (groups N - labels N)

theorem rowBit_table (T : OrderedFiber.Table N) (j : Group N) (old rank : ℕ) :
    rowBit T j old rank = (T.half j old rank, labels N + (groups N - labels N)) := by
  simp only [rowBit, rowAcc_spec _ _ _ _ le_rfl, Bool.false_xor, Nat.zero_add,
    OrderedFiber.Table.half, OrderedFiber.Table.lookup, Nat.testBit_xor]

theorem rowBit_spec (v : Valid N) (j : Group N) (old rank : ℕ) :
    rowBit (OrderedFiber.table v) j old rank = (halfBit v j old rank, groups N) := by
  rw [rowBit_table, OrderedFiber.compact_half, Nat.add_sub_of_le v.le]

#check rowAcc_spec
#print axioms rowAcc_spec
#check rowBit
#print axioms rowBit
#check rowBit_table
#print axioms rowBit_table
#check rowBit_spec
#print axioms rowBit_spec
end PartialComposition.Secret.Linear.LocalRead
