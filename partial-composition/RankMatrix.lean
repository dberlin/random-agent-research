module
public import LinearDirectory

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- XOR precisely the columns selected by the low `m` bits of `x`. -/
def applyColumns (c : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m+1, x => applyColumns c m x ^^^ (if x.testBit m then c m else 0)

theorem applyColumns_congr {m : ℕ} {c d : ℕ → ℕ} (h : ∀ i, i < m → c i = d i)
    (x : ℕ) : applyColumns c m x = applyColumns d m x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [applyColumns, applyColumns, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)),
      h m (Nat.lt_succ_self m)]

private theorem next_bit (x i : ℕ) :
    x % 2^(i+1) = (x % 2^i) ^^^ (if x.testBit i then 2^i else 0) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  rcases lt_trichotomy j i with lt | rfl | gt
  · simp [lt, Nat.lt_succ_of_lt lt, apply_ite (fun n : ℕ => n.testBit j), Nat.ne_of_gt lt]
  · cases x.testBit j <;> simp
  · simp [Nat.not_lt_of_ge gt.le, Nat.not_lt_of_ge (Nat.succ_le_of_lt gt),
      apply_ite (fun n : ℕ => n.testBit j), Nat.ne_of_lt gt]

/-- The images of the `m` unit vectors suffice to evaluate an XOR-additive map. -/
theorem expand_columns {m : ℕ} (f : ℕ → ℕ) (zero : f 0 = 0)
    (add : ∀ x y, x < 2^m → y < 2^m → f (x ^^^ y) = f x ^^^ f y)
    (x : ℕ) (hx : x < 2^m) : applyColumns (fun i => f (2^i)) m x = f x := by
  have partialSum (i : ℕ) (hi : i ≤ m) :
      applyColumns (fun j => f (2^j)) i x = f (x % 2^i) := by
    induction i with
    | zero => rw [applyColumns, pow_zero, Nat.mod_one, zero]
    | succ i ih =>
      have lt : 2^i < 2^m := Nat.pow_lt_pow_right (by decide) hi
      have low := (Nat.mod_lt x (by positivity : 0 < 2^i)).trans lt
      rw [applyColumns, ih (Nat.le_of_succ_le hi), next_bit]
      cases x.testBit i
      · simp
      · exact (add _ _ low lt).symm
  simpa only [Nat.mod_eq_of_lt hx] using partialSum m le_rfl

#check applyColumns
#print axioms applyColumns
#check applyColumns_congr
#print axioms applyColumns_congr
#check expand_columns
#print axioms expand_columns
end PartialComposition.Secret.Linear
