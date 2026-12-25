module
public import SystemHigh
public import BitExpansion

@[expose] public section
namespace PartialComposition.Secret.Linear.Systematic
open OrderedFiber PrefixRank LocalRead
variable {N : ℕ}

/-- Only the low `m` rows of the directory are stored. The high rows
    simply copy the rank bits, independently of the label. -/
abbrev Bank (N : ℕ) := Vector (Label N) (groups N)

def bank (N : ℕ) (solve : ℕ → ℕ) : Bank N :=
  let H := Sweep.columns N
  Vector.ofFn fun j : Group N =>
    Fin.ofNat _ (solve (if j.val < labels N then 2^j.val else H[j.val].val))

def full (d : Bank N) (le : labels N ≤ groups N) : Table N where
  label i := Fin.ofNat _ (d[i.val]'(i.isLt.trans_le le)).val
  rank i :=
    let j := i.val + labels N
    have hj : j < groups N := by unfold j; omega
    Fin.ofNat _ (2^j ^^^ d[j].val)

theorem bank_eq (v : Valid N) {solve : ℕ → ℕ} (h : Low N solve) :
    full (bank N solve) v.le = table v := by
  dsimp only [full, table]
  congr 1
  · funext i
    have b : 2^i.val < 2^labels N := Nat.pow_lt_pow_right (by decide) i.isLt
    let s : Label N := ⟨_,b⟩
    have e := (bucket_formula v h s 0 (by positivity)).1
    have lo := (h _ b).1
    have fit := lo.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) v.le)
    simp only [combine, Nat.zero_mul, sample_zero, Fin.val_zero, Nat.xor_zero, Nat.zero_xor, s] at e
    apply Fin.ext
    simp only [bank, Vector.getElem_ofFn, ite_eq_left i.isLt, Fin.val_ofNat, Nat.mod_eq_of_lt lo,
      Nat.mod_eq_of_lt fit, e]
  · funext i
    let j := i.val + labels N
    have hj : j < groups N := by unfold j; omega
    have hi : 2^i.val < 2^(groups N-labels N) := Nat.pow_lt_pow_right (by decide) i.isLt
    have e := (bucket_formula v h 0 _ hi).1
    simp only [combine, ← pow_add, Fin.val_zero, Nat.zero_xor] at e
    have b := (h _ (sample N (2^j)).isLt).1
    have fit := b.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) v.le)
    have small := Nat.xor_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) hj) fit
    have col : (Sweep.columns N)[j] = sample N (2^j) := by
      rw [Sweep.columns_eq]; exact column_eq (N:=N) ⟨j,hj⟩
    apply Fin.ext
    change (Fin.ofNat (2^groups N) (2^j ^^^ (bank N solve)[j].val)).val = bucket v 0 (2^i.val)
    simp only [bank, Vector.getElem_ofFn, ite_eq_right (by unfold j; omega : ¬ j < labels N),
      col, Fin.val_ofNat, Nat.mod_eq_of_lt b, Nat.mod_eq_of_lt small]
    exact e.symm

theorem high_bit (v : Valid N) (s : Label N) (r : ℕ) (hr : r < 2^(groups N-labels N))
    {solve : ℕ → ℕ} (h : Low N solve) (j : ℕ) :
    (bucket v s.val r).testBit (labels N + j) = r.testBit j := by
  have e := (bucket_formula v h s r hr).2
  rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, e]

#check bank_eq
#print axioms bank_eq
#check high_bit
#print axioms high_bit
end PartialComposition.Secret.Linear.Systematic
