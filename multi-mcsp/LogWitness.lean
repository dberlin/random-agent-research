module

public import LogHitting

@[expose] public section
noncomputable section
namespace Multi.Hard.LogRows
open Multi.ParityEdges Finset

/-- A positive binary word has a set bit whose weight exceeds half its
    value. No restriction on the leading zeroes is needed. -/
theorem large_bit (x : List Bool) (pos : 0 < rank x) :
    ∃ i, i < x.length ∧ x[i]? = some true ∧ rank x < 2^(i+1) := by
  induction x with
  | nil => simp [rank] at pos
  | cons a x ih =>
    rw [rank,Nat.bit_val] at pos ⊢
    by_cases zero : rank x = 0
    · have one : a = true := by cases a <;> simp_all
      exact ⟨0,by simp,by simp [one],by rw [zero,one]; decide⟩
    obtain ⟨i,lt,hit,high⟩ := ih (Nat.pos_of_ne_zero zero)
    refine ⟨i+1,by simpa using lt,hit,?_⟩
    rw [pow_succ _ (i+1)]
    have := Bool.toNat_le a
    omega

theorem read_forces {b : ℕ} (r : Row b) (x y : Cube b)
    (agree : ∀ i ∈ (run x r).2, y i = x i) : (run y r).1 = (run x r).1 := by
  induction r with
  | leaf => rfl
  | test j next ih =>
    have h := agree j (mem_insert_self ..)
    rw [run,run,h]
    exact ih (x j) fun i hi => agree i (mem_insert_of_mem hi)

/-- Under the ordinary little-endian binary budget convention the odd
    candidate keeps a single large set bit, not necessarily the other rows. -/
theorem transfer_bit {b k d : ℕ} (hk : k < b) (hd : 0 < d) (enough : b*2^(k+1) < 2^d)
    (rs : List (Row b)) (x : Cube b) (short : width rs x ≤ k) (pos : 0 < rank (output rs x)) :
    ∃ seed < 2^(d+d), parity (candidate b d seed) = true ∧
      rank (output rs x) < 2 * rank (output rs (candidate b d seed)) := by
  obtain ⟨i,hi,one,high⟩ := large_bit _ pos
  have lt : i < rs.length := by simpa [output] using hi
  let row := rs[i]
  have le : (run x row).2.card ≤ k := by
    classical
    exact (Finset.le_sup (f := fun r => (run x r).2.card)
      (List.mem_toFinset.mpr (List.getElem_mem lt))).trans short
  obtain ⟨seed,bound,odd,agree⟩ := hit hk hd enough _ le x
  let y := candidate b d seed
  have bit : (rank (output rs y)).testBit i = true := by
    rw [test_rank]
    have step := read_forces rs[i] x y agree
    simpa [output,lt,step] using one
  have val : 2^i ≤ rank (output rs y) := by
    by_contra! h
    rw [Nat.testBit_lt_two_pow h] at bit
    cases bit
  rw [pow_succ'] at high
  exact ⟨seed,bound,odd,high.trans_le (Nat.mul_le_mul_left _ val)⟩

end Multi.Hard.LogRows
