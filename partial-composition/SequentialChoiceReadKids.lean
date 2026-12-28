module
public import SequentialChoiceRead

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime
variable {N b u w : ℕ}

/- Every parent yields one ordered block of children. `q` is the tail of
   the computed sibling pattern. Each low field ends at a separator. The
   index and slot make complete round trips per child, with the increment
   fused into writing the index. Only the output is accumulated leftward. -/
inductive Kids where
  | next (q i slot : List Bool) (lows out : Track)
  | low (digit : Bool) (q i slot : List Bool) (lows out : Track)
  | index (carry : Bool) (q i rev slot : List Bool) (lows out : Track)
  | home (q rev i slot : List Bool) (lows out : Track)
  | field (q i slot rev : List Bool) (lows out : Track)
  | restore (q i rev slot : List Bool) (lows out : Track)
  | halt (i slot : List Bool) (lows out : Track)

def Kids.live : Kids → Prop
  | .halt .. => False
  | _ => True

def kidStep : Kids → Kids
  | .next (d::q) i s a o => .low d q i s a o
  | .next [] i s a o => .halt i s a o
  | .low d q i s (some x::a) o => .low d q i s a (some x::o)
  | .low d q i s (none::a) o => .index true q i [] s a (some d::o)
  | .index c q (x::i) r s a o => .index (c && x) q i ((x ^^ c)::r) s a (some x::o)
  | .index _ q [] r s a o => .home q r [] s a o
  | .home q (x::r) i s a o => .home q r (x::i) s a o
  | .home q [] i s a o => .field q i s [] a o
  | .field q i (x::s) r a o => .field q i s (x::r) a (some x::o)
  | .field q i [] r a o => .restore q i r [] a o
  | .restore q i (x::r) s a o => .restore q i r (x::s) a o
  | .restore q i [] s a o => .next q i s a (none::o)
  | pc => pc

private def pushBits (xs : List Bool) (o : Track) := (xs.map some).reverse ++ o

private theorem push_cons (x : Bool) (xs : List Bool) (o : Track) :
    pushBits (x::xs) o = pushBits xs (some x::o) := by
  rw [pushBits,List.map_cons,List.reverse_cons,List.append_assoc]; rfl

private theorem low_run (d : Bool) (q i s xs : List Bool) (a o : Track) :
    Path kidStep Kids.live (.low d q i s (record xs ++ a) o) (xs.length+1)
      (.index true q i [] s a (some d::pushBits xs o)) := by
  induction xs generalizing o with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih => rw [List.length_cons,push_cons]; exact .more trivial (ih (some x::o))

private theorem idx_run (q s : List Bool) (a : Track) (b j : ℕ) (c : Bool) (r : List Bool) (o : Track) :
    Path kidStep Kids.live (.index c q (mask b j) r s a o) (2*b+1)
      (.home q r (mask b (j+c.toNat)) s a (pushBits (mask b j) o)) := by
  induction b generalizing j c r o with
  | zero => exact .more trivial (.nil _)
  | succ b ih =>
    have split (x : ℕ) : mask (b+1) x = x.testBit 0 :: mask b (x/2) := by
      simp [mask,List.ofFn_succ,Nat.testBit_succ]
    have lo : (j+c.toNat).testBit 0 = (j.testBit 0 ^^ c) := by
      rw [Nat.testBit_zero,Nat.testBit_zero]
      cases c <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.xor_true,Bool.xor_false,
        Nat.add_zero]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    have hi : (j+c.toNat)/2 = j/2 + (c && j.testBit 0).toNat := by
      rw [Nat.testBit_zero]
      by_cases h : j%2 = 1 <;> cases c <;> simp [h] <;> omega
    rw [split,split,lo,hi,push_cons,show 2*(b+1)+1 = 2*b+1+1+1 by omega]
    exact .more trivial ((ih (j/2) (c && j.testBit 0) ((j.testBit 0 ^^ c)::r)
      (some (j.testBit 0)::o)).last trivial)

private theorem slot_run (q i s r : List Bool) (a o : Track) :
    Path kidStep Kids.live (.field q i s r a o) (2*s.length+1)
      (.restore q i r s a (pushBits s o)) := by
  induction s generalizing r o with
  | nil => exact .more trivial (.nil _)
  | cons x s ih =>
    rw [List.length_cons,push_cons,show 2*(s.length+1)+1 = 2*s.length+1+1+1 by omega]
    exact .more trivial ((ih (x::r) (some x::o)).last trivial)

private theorem packed_digits (u w : ℕ) (j : Group N) (slot low : ℕ) (d : Bool) :
    mask (u+1+bits N+w) (Addresses.pack u w j slot low d) =
      mask u low ++ [d] ++ mask (bits N) j.val ++ mask w slot := by
  let len := u+1+bits N+w
  let f := fun i : Fin len =>
    if i.val < u then low.testBit i.val
    else if i.val = u then d
    else if i.val < u+1+bits N then j.val.testBit (i.val-(u+1))
    else slot.testBit (i.val-(u+1+bits N))
  have eq : mask len (Addresses.pack u w j slot low d) = List.ofFn f := by
    unfold mask
    apply congrArg List.ofFn
    funext i
    exact (word_bit ((word len).symm f) i).symm.trans (congrFun ((word len).apply_symm_apply f) i)
  rw [eq]
  have length (n x : ℕ) : (mask n x).length = n := List.length_ofFn
  apply List.ext_getElem
  · simp only [List.length_ofFn,List.length_append,length,List.length_cons,List.length_nil,len]
  · intro i _ _
    rw [List.getElem_ofFn]
    simp only [f]
    by_cases hi : i < u+1+bits N
    · rw [List.getElem_append_left (by simp only [List.length_append,length,List.length_singleton]; omega),
        ite_eq_left hi]
      by_cases h : i < u+1
      · rw [List.getElem_append_left (by simp only [List.length_append,length,List.length_singleton]; omega)]
        by_cases hu : i < u
        · rw [ite_eq_left hu,List.getElem_append_left (by rw [length]; exact hu)]
          simp only [mask,List.getElem_ofFn]
        · have : i = u := by omega
          subst i; simp [length,List.getElem_append_right]
      · rw [ite_eq_right (by omega : ¬i < u),ite_eq_right (by omega : i ≠ u),
          List.getElem_append_right (by simp only [List.length_append,length,List.length_singleton]; omega)]
        simp only [List.length_append,List.length_singleton,mask,List.length_ofFn,List.getElem_ofFn]
    · rw [ite_eq_right (by omega : ¬i < u),ite_eq_right (by omega : i ≠ u),ite_eq_right hi,
        List.getElem_append_right (by simp only [List.length_append,length,List.length_singleton]; omega)]
      simp only [List.length_append,List.length_singleton,mask,List.length_ofFn,List.getElem_ofFn]

def childTime (b u w : ℕ) := u+2*b+2*w+6

private theorem kid_run (u w : ℕ) (j : Group N) (slot low : ℕ) (d : Bool) (q : List Bool)
    (a o : Track) :
    let out := record (mask (u+1+bits N+w) (Addresses.pack u w j slot low d))
    Path kidStep Kids.live
      (.next (d::q) (mask (bits N) j.val) (mask w slot) (record (mask u low) ++ a) o)
      (childTime (bits N) u w)
      (.next q (mask (bits N) (j.val+1)) (mask w slot) a (out.reverse ++ o)) := by
  let i := mask (bits N) j.val
  let s := mask w slot
  let r := some d::pushBits (mask u low) o
  have p := low_run d q i s (mask u low) a o
  rw [show (mask u low).length = u from List.length_ofFn] at p
  have mid := (idx_run q s a (bits N) j.val true [] r).last trivial
  have last := (slot_run q (mask (bits N) (j.val+1)) s [] a (pushBits i r)).last trivial
  rw [show s.length = w from List.length_ofFn] at last
  dsimp only
  have eq : (record (mask (u+1+bits N+w) (Addresses.pack u w j slot low d))).reverse ++ o =
      none::pushBits s (pushBits i r) := by
    rw [packed_digits]
    simp only [s,i,r,record,pushBits,List.map_append,List.map_cons,List.reverse_append,
      List.reverse_cons,List.reverse_nil,List.nil_append,List.append_assoc,List.cons_append]
  rw [eq,childTime,show u+2*bits N+2*w+6 = (u+1)+(2*bits N+1+1)+(2*w+1+1)+1 by omega]
  exact .more trivial ((p.trans mid).trans last)

private theorem many (u w slot : ℕ) (n j : ℕ) (fit : j+n ≤ groups N) (q : Fin n → Bool)
    (x : Fin n → ℕ) (a o : Track) :
    let words := List.ofFn fun i : Fin n => Addresses.pack u w (N:=N) ⟨j+i.val,by omega⟩ slot (x i) (q i)
    Path kidStep Kids.live
      (.next (List.ofFn q) (mask (bits N) j) (mask w slot) (row u (List.ofFn x) ++ a) o)
      (n*childTime (bits N) u w) (.next [] (mask (bits N) (j+n)) (mask w slot) a
        ((row (u+1+bits N+w) words).reverse ++ o)) := by
  induction n generalizing j o with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ n ih =>
    let z : Group N := ⟨j,by omega⟩
    let r := record (mask (u+1+bits N+w) (Addresses.pack u w z slot (x 0) (q 0)))
    let tail := row u (List.ofFn fun i : Fin n => x i.succ) ++ a
    have step := kid_run u w z slot (x 0) (q 0) (List.ofFn fun i : Fin n => q i.succ) tail o
    have rest := ih (j+1) (by omega) (fun i => q i.succ) (fun i => x i.succ) (r.reverse ++ o)
    have cons (b y : ℕ) (ys : List ℕ) : row b (y::ys) = record (mask b y) ++ row b ys := rfl
    dsimp only
    simp only [List.ofFn_succ,cons,List.reverse_append,List.append_assoc,Nat.succ_mul,
      Nat.add_comm (n*childTime (bits N) u w),Fin.val_zero,Nat.add_zero,Fin.val_succ,
      show j+(n+1) = j+1+n by omega]
    have add (i : Fin n) : j+(i.val+1) = j+1+i.val := by omega
    simp only [add]
    exact step.trans rest

/-- A full sibling group in order, including rollover of the group cursor.
    The input and output tails allow immediate chaining across parents. -/
theorem kids_run (N u w slot : ℕ) (q : Group N → Bool) (x : Group N → ℕ) (a o : Track) :
    let words := List.ofFn fun j => Addresses.pack u w j slot (x j) (q j)
    Path kidStep Kids.live
      (.next (List.ofFn q) (mask (bits N) 0) (mask w slot) (row u (List.ofFn x) ++ a) o)
      (groups N*childTime (bits N) u w+1)
      (.halt (mask (bits N) 0) (mask w slot) a ((row (u+1+bits N+w) words).reverse ++ o)) := by
  have path := many (N:=N) u w slot (groups N) 0 (by omega) q x a o
  have wrap : mask (bits N) (groups N) = mask (bits N) 0 := by
    apply List.ext_getElem
    · simp [mask]
    · intro i hi _
      have lt : i < bits N := by simpa [mask] using hi
      simp [mask,groups,Nat.testBit_two_pow,Ne.symm lt.ne]
  simp only [Nat.zero_add,wrap] at path
  exact path.last trivial

#check kids_run
#print axioms kids_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
