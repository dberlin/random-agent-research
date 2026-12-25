module
public import RankBucket
public import RankMatrix

@[expose] public section
namespace PartialComposition.Secret.Linear.OrderedFiber
variable {N : ℕ}

/-- One column for each label or rank bit, each column a `k`-bit word. -/
structure Table (N : ℕ) where
  label : Fin (labels N) → Fin (2^groups N)
  rank : Fin (groups N-labels N) → Fin (2^groups N)

def table (v : Valid N) : Table N where
  label i := ⟨_, bucket_lt v (2^i.val) 0⟩
  rank i := ⟨_, bucket_lt v 0 (2^i.val)⟩

def column {k m : ℕ} (c : Fin m → Fin (2^k)) (i : ℕ) : ℕ :=
  if h : i < m then (c ⟨i,h⟩).val else 0

def Table.lookup (T : Table N) (s r : ℕ) : ℕ :=
  applyColumns (column T.label) (labels N) s ^^^
  applyColumns (column T.rank) (groups N-labels N) r

theorem table_bits (v : Valid N) :
    labels N * groups N + (groups N-labels N) * groups N = (groups N)^2 := by
  rw [← Nat.add_mul, Nat.add_sub_of_le v.le, pow_two]

theorem table_lookup (v : Valid N) (s r : ℕ) (hs : s < 2^labels N)
    (hr : r < 2^(groups N-labels N)) : (table v).lookup s r = bucket v s r := by
  have pos : 0 < 2^(groups N-labels N) := by positivity
  have zero : bucket v 0 0 = 0 := by
    simpa only [Nat.xor_self] using bucket_add v 0 0 0 0 pos pos
  have l : applyColumns (column (table v).label) (labels N) s = bucket v s 0 := by
    refine (applyColumns_congr (d:=fun i => bucket v (2^i) 0) ?_ s).trans
      (expand_columns (fun x => bucket v x 0) zero ?_ s hs)
    · intro i h; simp [column,h,table]
    · intro a b _ _; simpa only [Nat.xor_zero] using bucket_add v a b 0 0 pos pos
  have q : applyColumns (column (table v).rank) (groups N-labels N) r = bucket v 0 r := by
    refine (applyColumns_congr (d:=fun i => bucket v 0 (2^i)) ?_ r).trans
      (expand_columns (bucket v 0) zero ?_ r hr)
    · intro i h; simp [column,h,table]
    · intro a b ha hb; simpa only [Nat.xor_zero] using bucket_add v 0 0 a b ha hb
  rw [Table.lookup, l, q, ← bucket_add v _ _ _ _ pos hr, Nat.xor_zero, Nat.zero_xor]

/-- This version of the lookup needs only the matrix, not the greedy construction
    or a stored list of patterns. -/
def Table.half (T : Table N) (j : Group N) (old rank : ℕ) : Bool :=
  (T.lookup ((old+1) % 2^labels N) (rank % 2^(groups N-labels N))).testBit j.val

theorem compact_half (v : Valid N) : (table v).half = LocalRead.halfBit v := by
  funext j old rank
  rw [Table.half, table_lookup v _ _ (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))]
  let s := Fin.ofNat (2^labels N) (old+1)
  let r := Fin.ofNat (2^(groups N-labels N)) rank
  change (bucket v s.val r.val).testBit j.val = _
  unfold bucket
  dsimp only
  rw [Fin.ofNat_val_eq_self s, Fin.ofNat_val_eq_self r, ← word_bit, Equiv.apply_symm_apply]
  rfl

#check table_bits
#print axioms table_bits
#check table_lookup
#print axioms table_lookup
#check compact_half
#print axioms compact_half
end PartialComposition.Secret.Linear.OrderedFiber
