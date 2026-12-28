module
public import SequentialChoiceDirectoryPass

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion (flatBits flatBits_length)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N m k : ℕ}

private theorem through (pos : 0 < m) (j : ℕ) (x : Fin k → Fin (2^m)) (o : List Bool) :
    let s := row m (List.ofFn fun i => (x i).val)
    let dst := flatBits m (List.ofFn fun i => dirWord (j+i.val) (x i))
    Path directoryStep DirectoryPC.live (dirAt m j s o) (k*(3*m+2))
      (dirAt m (j+k) [] (dst.reverse ++ o)) := by
  induction k generalizing j o with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ k ih =>
    let t := row m (List.ofFn fun i : Fin k => (x i.succ).val)
    let digits := mask m (dirWord j (x 0))
    let rest := flatBits m (List.ofFn fun i : Fin k => dirWord (j+1+i.val) (x i.succ))
    have src : row m (List.ofFn fun i => (x i).val) = record (mask m (x 0).val) ++ t := by
      rw [List.ofFn_succ]; rfl
    have dest : flatBits m (List.ofFn fun i => dirWord (j+i.val) (x i)) = digits ++ rest := by
      rw [List.ofFn_succ]
      have eq : (fun i : Fin k => dirWord (j+i.succ.val) (x i.succ)) =
          (fun i : Fin k => dirWord (j+1+i.val) (x i.succ)) := by
        funext i
        rw [Fin.val_succ,show j+(i.val+1) = j+1+i.val by omega]
      rw [eq]; rfl
    dsimp only
    rw [src,dest,List.reverse_append,List.append_assoc,Nat.succ_mul,
      Nat.add_comm (k*(3*m+2)),show j+(k+1) = j+1+k by omega]
    exact (directory_pass pos j (x 0) t o).trans
      (ih (j+1) (fun i => x i.succ) (digits.reverse ++ o))

private theorem finish (m j : ℕ) (dst : List Bool) :
    Path directoryStep DirectoryPC.live (dirAt m j [] dst.reverse)
      (m+dst.length+3) (.halt dst) := by
  have clear (i : List Bool) : Path directoryStep DirectoryPC.live (.clear i dst.reverse)
      (i.length+1) (.rewind dst.reverse []) := by
    induction i with
    | nil => exact .more trivial (.nil _)
    | cons b i ih => exact .more trivial ih
  have back (l r : List Bool) : Path directoryStep DirectoryPC.live (.rewind l r)
      (l.length+1) (.halt (l.reverse ++ r)) := by
    induction l generalizing r with
    | nil => exact .more trivial (.nil _)
    | cons b l ih =>
      rw [List.length_cons,List.reverse_cons,List.append_assoc]
      exact .more trivial (ih (b::r))
  have a := clear (mask m (2^j))
  rw [show (mask m (2^j)).length = m from List.length_ofFn] at a
  have b := back dst.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at b
  rw [show m+dst.length+3 = m+1+(dst.length+1)+1 by omega]
  exact .more trivial (a.trans b)

/-- First-record round trip, all inverse passes, cursor cleanup and
    final rewind to the low bit of column zero. -/
def directoryTime (m k : ℕ) := 2*m+2 + k*(3*m+2) + (m+k*m+3)

private theorem convert (pos : 0 < m) (nonempty : 0 < k) (x : Fin k → Fin (2^m)) :
    let s := row m (List.ofFn fun i => (x i).val)
    let dst := flatBits m (List.ofFn fun i => dirWord i.val (x i))
    Path directoryStep DirectoryPC.live (directoryStart s) (directoryTime m k) (.halt dst) := by
  let s := row m (List.ofFn fun i => (x i).val)
  let dst := flatBits m (List.ofFn fun i => dirWord i.val (x i))
  have beginTape : Path directoryStep DirectoryPC.live (directoryStart s) (2*m+2) (dirAt m 0 s []) := by
    unfold s
    cases k with
    | zero => omega
    | succ k =>
      rw [List.ofFn_succ]
      exact directory_begin pos (x 0).val (row m (List.ofFn fun i : Fin k => (x i.succ).val))
  have mid := through pos 0 x []
  simp only [Nat.zero_add,List.append_nil] at mid
  have last := finish m k dst
  rw [show dst.length = k*m by simp only [dst,flatBits_length,List.length_ofFn]] at last
  exact (beginTape.trans mid).trans last

private theorem vector_words (a : Vector (Fin (2^m)) k) :
    a.toList.map Fin.val = List.ofFn fun i : Fin k => a[i.val].val := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp

/-- The compact bank, in the same flat low-first representation as the
    sequential reader. No field separators or high rank wires are stored. -/
def directoryBits (N : ℕ) :=
  flatBits (labels N) ((Systematic.directory N).toList.map Fin.val)

theorem directory_run (large : 16 ≤ depth N) :
    let m := labels N
    let k := groups N
    Path directoryStep DirectoryPC.live (directoryStart (loopHistory (run m k).2))
      (directoryTime m k) (.halt (directoryBits N)) := by
  have n : 2 ≤ N := (by decide : 2 ≤ 2^51).trans (base_size large)
  have pos : 0 < labels N := Nat.clog_pos (by decide)
    (lt_of_lt_of_le (by decide : 1 < 2^8) (Nat.pow_le_pow_left n 8))
  have nonempty : 0 < groups N := Nat.two_pow_pos _
  let x := fun i : Group N => (run (labels N) (groups N)).2[i.val]
  have bank : (fun i : Group N => (Systematic.directory N)[i.val].val) =
      (fun i : Group N => dirWord i.val (x i)) := by
    funext i
    simp only [Systematic.directory,Systematic.bank,columns,Vector.getElem_ofFn,Fin.val_ofNat,
      dirWord,dirInput,x]
  dsimp only
  rw [loopHistory,vector_words,directoryBits,vector_words,bank]
  exact convert pos nonempty x

/-- Coordinate-level output for downstream sequential lookup. -/
theorem directory_digit (j : Group N) (i : Fin (labels N)) :
    (directoryBits N)[j.val * labels N + i.val]? =
      some ((Systematic.directory N)[j.val].val.testBit i.val) := by
  let xs := (Systematic.directory N).toList.map Fin.val
  have hj : j.val < xs.length := by simp [xs]
  have cut : xs = xs.take j.val ++ xs[j.val] :: xs.drop (j.val+1) := by
    rw [← List.drop_eq_getElem_cons hj,List.take_append_drop]
  have len : (flatBits (labels N) (xs.take j.val)).length = j.val * labels N := by
    rw [flatBits_length,List.length_take_of_le hj.le]
  have split : directoryBits N = flatBits (labels N) (xs.take j.val) ++
      (mask (labels N) xs[j.val] ++ flatBits (labels N) (xs.drop (j.val+1))) := by
    change flatBits (labels N) xs = _
    conv => lhs; rw [cut,flatBits,List.flatMap_append]
    rfl
  rw [split,← len,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp [mask])]
  simp [mask,xs]

#check directory_run
#print axioms directory_run
#check directory_digit
#print axioms directory_digit
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
