module

public import BasisScatter

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.RowBasis.Build
open LocalRead ParityPrice.Tariff PrefixRank.Borrow OrderedFiber
variable {N : ℕ}

structure Data (N : ℕ) where
  matrix : Matrix N
  keys : Directory N
  columns : Vector (Label N) (groups N)
  counts : PrefixRank.Borrow.Bank N

/-- A column visit computes the k-bit-row weight by one AND-XOR chain
    per column and accumulates one count. A comparison visit reads the
    candidate and incumbent prices, tests the low prefix, and updates the
    incumbent. The inverse loop clears one cell, computes one dot product
    per row and writes the preimage. The two extra visits per mask row
    cover initializing the coordinate row, the width test and its store. -/
def actions (m k M : ℕ) := M*(k+1) + m*(M+2) + M*(m+2)

def build (N : ℕ) : Data N × ℕ :=
  let H := generateColumns N
  let W := store (weights N H.1)
  let R := Vector.ofFn (selectRow N W)
  let D := inverse N R
  let C := fill H.1 (groups N) le_rfl
  (⟨R,D,H.1,C.1⟩,H.2+C.2+visit (groups N)*actions (labels N) (groups N) (scan (labels N)).length)

lemma built (N : ℕ) : (build N).1 =
    ⟨generate N,inverse N (generate N),PrefixRank.columns N,stored (PrefixRank.columns N)⟩ := by
  simp only [build,generate,generateColumns_spec,PrefixRank.Borrow.cache_spec]

/-- The returned register is the entire k-bit word. The rank is zero
    extended, one key is read, and all k bits are written. -/
def query (A : Data N) (s : Label N) (r : Fin (2^(groups N-labels N))) :=
  let x := A.keys[s.val]
  let out := descend A.columns A.counts (groups N) le_rfl x (Fin.ofNat _ r.val)
  (out.1,visit (groups N)+out.2)

private lemma bit_of_bucket (v : Valid N) (x r : ℕ) (j : Group N) :
    (bucket v x r).testBit j.val = halfBit v j x r := by
  simp only [bucket,halfBit]
  rw [← word_bit,Equiv.apply_symm_apply]

lemma query_spec (v : Valid N) (s : Label N) (r : Fin (2^(groups N-labels N))) :
    let out := query (build N).1 s r
    (∀ j : Group N, out.1.val.testBit j.val = ((rows v).pattern s r).val j) ∧
      out.2 = visit (groups N) + groups N * digitCost (labels N) (groups N+1) := by
  let y := (inverse N (generate N))[s.val]
  have hr : r.val < 2^(groups N+1) :=
    r.isLt.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have cast : (Fin.ofNat (2^(groups N+1)) r.val).val = r.val := by
    rw [Fin.val_ofNat,Nat.mod_eq_of_lt hr]
  obtain ⟨eq,cost⟩ := bucket_spec v y (Fin.ofNat _ r.val) (by rw [cast]; exact r.isLt)
  rw [cast] at eq
  rw [built]
  refine ⟨fun j => ?_,congrArg (visit (groups N) + ·) cost⟩
  exact (congrArg (fun x : ℕ => x.testBit j.val) eq).trans
    ((bit_of_bucket v y r.val j).trans (ordered v s r j))

end PartialComposition.Secret.Linear.RowBasis.Build
