module
public import SequentialChoiceReadScan

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open OrderedFiber LocalRead
open BitTime.Addresses.StageSynthesis.IndexConversion (flatBits)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

private theorem packed_eq (large : 16 ≤ depth N) :
    let T := Systematic.full (Systematic.directory N) (valid large).le
    directoryBits N = columnBits (labels N) (labels N) (column T.label) ++
      columnBits (labels N) (groups N-labels N) (column T.rank) := by
  let m := labels N
  let k := groups N
  let a := Systematic.directory N
  have le : m ≤ k := (valid large).le
  let T := Systematic.full a le
  let lo := List.ofFn fun i : Fin m => column T.label i.val
  let hi := List.ofFn fun i : Fin (k-m) => column T.rank i.val
  let d := a.toList.map Fin.val
  have len : d.length = k := by simp [d,a,k]
  have atD (j : ℕ) (hj : j < k) : d[j]'(by omega) = a[j].val := by simp [d]
  have low (i : Fin m) : column T.label i.val = (a[i.val]'(i.isLt.trans_le le)).val := by
    have fit := (a[i.val]'(i.isLt.trans_le le)).isLt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) le)
    rw [column,dite_eq_left i.isLt]
    exact Nat.mod_eq_of_lt fit
  have high (i : Fin (k-m)) : mask m (column T.rank i.val) =
      mask m (a[i.val+m]'(by omega)).val := by
    apply List.ext_getElem
    · simp [mask]
    · intro j hj _
      have h : j < m := by simpa [mask] using hj
      have hk : j < groups N := h.trans_le le
      have ne : i.val + labels N ≠ j := by unfold m at h; omega
      simp only [mask,List.getElem_ofFn]
      rw [column,dite_eq_left i.isLt]
      change ((2^(i.val+labels N) ^^^ (a[i.val+m]'(by omega)).val) % 2^groups N).testBit j = _
      rw [Nat.testBit_mod_two_pow,Nat.testBit_xor,Nat.testBit_two_pow]
      simp [hk,ne]
  have same : d.map (mask m) = (lo ++ hi).map (mask m) := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_append,len,lo,hi,List.length_ofFn]; omega
    · intro j hj hj'
      simp only [List.getElem_map]
      have hjk : j < k := by simpa [len] using hj
      rw [atD j hjk]
      by_cases h : j < m
      · rw [List.getElem_append_left (by simpa [lo] using h)]
        simp only [lo,List.getElem_ofFn,low]
      · rw [List.getElem_append_right (by simp only [lo,List.length_ofFn]; omega)]
        simp only [lo,hi,List.length_ofFn,List.getElem_ofFn]
        have hit := high ⟨j-m,by omega⟩
        simp only [Nat.sub_add_cancel (not_lt.mp h)] at hit
        exact hit.symm
  change d.flatMap (mask m) = lo.flatMap (mask m) ++ hi.flatMap (mask m)
  rw [← List.flatMap_append]
  have flat (xs : List ℕ) : xs.flatMap (mask m) = (xs.map (mask m)).flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.flatMap_cons,List.map_cons,List.flatten_cons,ih]
  rw [flat,flat,same]

def siblingBits (T : Table N) (old rank : ℕ) :=
  List.ofFn fun j : Group N => (rowBit T j old rank).1

private theorem low_high (large : 16 ≤ depth N) (x y : ℕ) :
    let m := labels N
    let n := groups N-m
    let T := Systematic.full (Systematic.directory N) (valid large).le
    mask m (T.lookup (x % 2^m) (y % 2^n)) ++ mask n (y % 2^n) = siblingBits T x y := by
  let m := labels N
  let n := groups N-m
  let T := Systematic.full (Systematic.directory N) (valid large).le
  have le := (valid large).le
  have eq : m+n = groups N := Nat.add_sub_of_le le
  have high (i : ℕ) : (T.lookup (x % 2^m) (y % 2^n)).testBit (m+i) = (y % 2^n).testBit i := by
    have small := Nat.mod_lt x (Nat.two_pow_pos m)
    have bound := Nat.mod_lt y (Nat.two_pow_pos n)
    unfold T
    rw [Systematic.directory_eq large,table_lookup _ _ _ small bound]
    exact Systematic.rank_wires large ⟨_,small⟩ _ bound i
  change mask m (T.lookup (x % 2^m) (y % 2^n)) ++ mask n (y % 2^n) = siblingBits T x y
  unfold siblingBits
  apply List.ext_getElem
  · simp only [mask,List.length_append,List.length_ofFn,eq]
  · intro i _ _
    simp only [List.getElem_ofFn,rowBit_table]
    by_cases h : i < m
    · rw [List.getElem_append_left (by simpa [mask] using h)]
      simp only [mask,List.getElem_ofFn]; rfl
    · rw [List.getElem_append_right (by simp only [mask,List.length_ofFn]; omega)]
      simp only [mask,List.length_ofFn,List.getElem_ofFn]
      exact (show (T.lookup (x % 2^m) (y % 2^n)).testBit i = (y % 2^n).testBit (i-m) from
        (congrArg (T.lookup (x % 2^m) (y % 2^n)).testBit (Nat.add_sub_of_le (not_lt.mp h))).symm.trans
          (high (i-m))).symm

private theorem mask_mod (w x : ℕ) : mask w (x % 2^w) = mask w x := by
  apply List.ext_getElem
  · simp [mask]
  · intro i _ _; simp [mask,Nat.testBit_mod_two_pow]

/-- One physical scan per parent yields the complete sibling pattern.
    The same packed directory is returned at home. Both selectors may be
    given by arbitrary naturals, since only the indicated low digits enter. -/
theorem siblings_run (large : 16 ≤ depth N) (x y : ℕ) :
    let m := labels N
    let n := groups N-m
    let T := Systematic.full (Systematic.directory N) (valid large).le
    Path readStep ReadPC.live (readStart (directoryBits N) (mask m x) (mask n y)) (readTime m n)
      (.halt (directoryBits N) (siblingBits T x y)) := by
  let m := labels N
  let n := groups N-m
  let T := Systematic.full (Systematic.directory N) (valid large).le
  have p := packed_read m n (column T.label) (column T.rank) (x % 2^m) (y % 2^n)
  have out := low_high large x y
  dsimp only at p out
  rw [← packed_eq large,mask_mod m x] at p
  unfold Table.lookup at out
  rw [out,mask_mod n y] at p
  exact p

theorem read_budget (large : 16 ≤ depth N) :
    readTime (labels N) (groups N-labels N) ≤ 2^16*(Nat.log 2 N+1)^2 := by
  let d := Nat.log 2 N+1
  have pd : 1 ≤ d := Nat.succ_pos _
  have hm : labels N ≤ 8*d := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
  have le := (valid large).le
  have size := (bit_scale large).2.1
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) d
  have charge : groups N * (3*labels N+4) ≤ 57344*d^2 := by
    refine (Nat.mul_le_mul size (show 3*labels N+4 ≤ 28*d by omega)).trans ?_
    exact le_of_eq (by unfold d; ring)
  have eq : readTime (labels N) (groups N-labels N) =
      groups N * (3*labels N+4) + 3*labels N+8 := by
    rw [readTime,Nat.add_assoc (2*labels N+3),← Nat.add_mul,Nat.add_sub_of_le le]
    have h := Nat.add_sub_of_le le
    nlinarith
  change readTime (labels N) (groups N-labels N) ≤ 2^16*d^2
  omega

#check siblings_run
#print axioms siblings_run
#check read_budget
#print axioms read_budget
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
