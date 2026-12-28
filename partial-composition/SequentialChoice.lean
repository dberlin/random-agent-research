module
public import SequentialSweepUpdate
public import SweepScan

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion
open SequentialArithmetic (Path Op borrow value_cell)
variable {m w : ℕ}

/- The only input is the row. The first record seeds a value tape;
   both index tapes start empty. A carry off the leftmost (high) digit
   grows the two index tapes together. Thus neither m nor w nor an
   initialized counter of the right width is an input. -/
inductive Choice where
  | seed (s l : Track) (rev : List Bool)
  | load (s l : Track) (rev v : List Bool)
  | next (s l : Track) (cur best v : List Bool)
  | cmp (s l : Track) (cur best v : List Bool) (borrow : Bool) (rev : List (Bool × Bool))
  | save (s l : Track) (cur best v : List Bool) (win : Bool) (rev : List (Bool × Bool))
  | inc (s l : Track) (cur best v : List Bool) (win carry : Bool) (rev : List (Bool × Bool))
  | back (s l : Track) (cur best v : List Bool) (rev : List (Bool × Bool))
  | clear (l : Track) (cur best v : List Bool)
  | erase (l : Track) (cur best : List Bool)
  | rewind (l s : Track) (best : List Bool)
  | halt (best : List Bool) (s : Track)

def Choice.live : Choice → Prop
  | .halt .. => False
  | _ => True

/-- A pair stack is two synchronous tracks. The borrow from candidate
    minus incumbent is the strict win bit. It selects the value on the
    return pass and the index during the subsequent increment. -/
def choiceStep : Choice → Choice
  | .seed (some x::s) l r => .seed s (some x::l) (x::r)
  | .seed (none::s) l r => .load s (none::l) r []
  | .load s l (x::r) v => .load s l r (x::v)
  | .load s l [] v => .next s l [] [] v
  | .next [] l i j v => .clear l i j v
  | .next s l i j v => .cmp s l i j v false []
  | .cmp (some x::s) l i j (y::v) c r =>
    .cmp s (some x::l) i j v (Op.sub.bit c x y).2 ((x,y)::r)
  | .cmp (none::s) l i j [] c r => .save s (none::l) i j [] c r
  | .save s l i j v b ((x,y)::r) => .save s l i j ((if b then x else y)::v) b r
  | .save s l i j v b [] => .inc s l i j v b true []
  | .inc s l (x::i) (y::j) v b c r =>
    let d := x ^^ c
    .inc s l i j v b (x && c) ((d,if b then d else y)::r)
  | .inc s l [] [] v b true r => .back s l [true] [b] v r
  | .inc s l [] [] v _ false r => .back s l [] [] v r
  | .back s l i j v ((x,y)::r) => .back s l (x::i) (y::j) v r
  | .back s l i j v [] => .next s l i j v
  | .clear l i j (_::v) => .clear l i j v
  | .clear l i j [] => .erase l i j
  | .erase l (_::i) j => .erase l i j
  | .erase l [] j => .rewind l [] j
  | .rewind (x::l) s j => .rewind l (x::s) j
  | .rewind [] s j => .halt j s
  | pc => pc

private theorem splitMask (p x : ℕ) :
    mask (p+1) x = x.testBit 0 :: mask p (x/2) := by
  simp [mask,List.ofFn_succ,Nat.testBit_succ]

private theorem seed_run (xs : List Bool) (s l : Track) (r : List Bool) :
    Path choiceStep Choice.live (.seed (record xs ++ s) l r) (2*xs.length+1)
      (.load s ((record xs).reverse ++ l) r xs) := by
  induction xs generalizing l r with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih =>
    rw [show record (x::xs) = some x::record xs from rfl,List.reverse_cons,
      List.append_assoc,List.length_cons,show 2*(xs.length+1)+1 = (2*xs.length+1)+1+1 by omega]
    exact .more trivial ((ih (some x::l) (x::r)).last trivial)

private theorem cmp_run (xs ys : List Bool) (size : ys.length = xs.length)
    (s l : Track) (i j : List Bool) (c : Bool) (r : List (Bool × Bool)) :
    let b := (SequentialArithmetic.scan .sub c xs ys).flag
    Path choiceStep Choice.live (.cmp (record xs ++ s) l i j ys c r) (2*xs.length+1)
      (.save s ((record xs).reverse ++ l) i j (if b then xs else ys) b r) := by
  induction xs generalizing ys l c r with
  | nil =>
    have : ys = [] := List.eq_nil_of_length_eq_zero size
    subst ys
    cases c <;> exact .more trivial (.nil _)
  | cons x xs ih =>
    cases ys with
    | nil => simp at size
    | cons y ys =>
      let d := (Op.sub.bit c x y).2
      have step := (ih ys (Nat.succ.inj size) (some x::l) d ((x,y)::r)).last trivial
      rw [choiceStep] at step
      rw [show record (x::xs) = some x::record xs from rfl,List.reverse_cons,
        List.append_assoc,List.length_cons,show 2*(xs.length+1)+1 = (2*xs.length+1)+1+1 by omega]
      have flag : (SequentialArithmetic.scan .sub c (x::xs) (y::ys)).flag = (SequentialArithmetic.scan .sub d xs ys).flag := rfl
      dsimp only
      rw [flag]
      cases h : (SequentialArithmetic.scan .sub d xs ys).flag <;> rw [h] at step <;> exact .more trivial step

/-- Width after an increment with incoming carry c. Used only to
    describe the path; the program detects overflow from the last bit. -/
def grown (p x : ℕ) (c : Bool) :=
  if 2^p ≤ x + c.toNat then p+1 else p

private theorem inc_run (s l : Track) (v : List Bool) (b : Bool) (p x y : ℕ)
    (hx : x < 2^p) (hy : y < 2^p) (c : Bool) (r : List (Bool × Bool)) :
    let q := grown p x c
    let z := x+c.toNat
    Path choiceStep Choice.live (.inc s l (mask p x) (mask p y) v b c r) (2*p+1)
      (.back s l (mask q z) (mask q (if b then z else y)) v r) := by
  induction p generalizing x y c r with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    have : y = 0 := by simpa using hy
    subst y
    cases c <;> cases b <;> exact .more trivial (.nil _)
  | succ p ih =>
    rw [pow_succ] at hx hy
    let a := x.testBit 0
    let d := a ^^ c
    let e := a && c
    have lo : (x+c.toNat).testBit 0 = d := by
      unfold d a; rw [Nat.testBit_zero,Nat.testBit_zero]
      cases c <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.xor_true,Bool.xor_false,
        Nat.add_zero]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    have hi : (x+c.toNat)/2 = x/2 + e.toNat := by
      unfold e a; rw [Nat.testBit_zero]
      by_cases h : x%2 = 1 <;> cases c <;> simp [h] <;> omega
    have q : grown (p+1) x c = grown p (x/2) e + 1 := by
      unfold grown; rw [pow_succ,← hi]; split_ifs <;> omega
    have step := (ih (x/2) (y/2) (by omega) (by omega) e
      ((d,if b then d else y.testBit 0)::r)).last trivial
    dsimp only at step ⊢
    rw [q,splitMask,splitMask,splitMask,splitMask,lo,hi,
      show 2*(p+1)+1 = (2*p+1)+1+1 by omega]
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte,lo,hi] at step ⊢ <;>
      exact .more trivial step

def width : ℕ → ℕ
  | 0 => 0
  | j+1 => grown (width j) j true

private theorem width_spec (j : ℕ) : j < 2^width j ∧ 2^width j < 2*(j+1) := by
  induction j with
  | zero => exact ⟨by decide,by decide⟩
  | succ j ih =>
    rw [width,grown,Bool.toNat_true]; split
    · rw [pow_succ]; omega
    · omega

private theorem width_last (m : ℕ) : width (2^m-1) = m := by
  have := Nat.two_pow_pos m
  obtain ⟨a,b⟩ := width_spec (2^m-1)
  apply le_antisymm
  · by_contra! h
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) h
    rw [pow_succ] at le
    omega
  · by_contra! h
    have lt := Nat.pow_lt_pow_right (by decide : 1 < 2) h
    omega

def restTime (w j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => (2*w+2*width j+5) + restTime w (j+1) n

private theorem one_run (s l : Track) (j best x y : ℕ) (le : best ≤ j)
    (hx : x < 2^w) (hy : y < 2^w) :
    let p := width j
    let q := width (j+1)
    let recd := record (mask w x)
    Path choiceStep Choice.live
      (.next (recd ++ s) l (mask p j) (mask p best) (mask w y)) (2*w+2*p+5)
      (.next s (recd.reverse ++ l) (mask q (j+1))
        (mask q (if x < y then j+1 else best)) (mask w (if x < y then x else y))) := by
  let p := width j
  let i := mask p j
  let k := mask p best
  have eq : (mask w y).length = (mask w x).length := by simp [mask]
  have cmp := cmp_run (mask w x) (mask w y) eq s l i k false []
  have flag : (SequentialArithmetic.scan .sub false (mask w x) (mask w y)).flag = decide (x < y) := by
    apply Bool.eq_iff_iff.mpr
    rw [borrow _ _ eq.le,decide_eq_true_eq]
    exact iff_of_eq (congrArg₂ (· < ·) (value_cell hx) (value_cell hy))
  dsimp only at cmp ⊢
  rw [flag,show (mask w x).length = w from List.length_ofFn] at cmp
  have fit := (width_spec j).1
  have inc := inc_run s ((record (mask w x)).reverse ++ l)
    (if x < y then mask w x else mask w y) (decide (x < y)) p j best fit (le.trans_lt fit) true []
  have enter : choiceStep (.next (record (mask w x) ++ s) l i k (mask w y)) =
      .cmp (record (mask w x) ++ s) l i k (mask w y) false [] := by
    cases mask w x <;> rfl
  rw [show 2*w+2*width j+5 = ((2*w+1+1)+(2*p+1)+1)+1 by unfold p; omega]
  refine .more trivial ?_
  rw [enter]
  by_cases h : x < y <;> simp only [h,decide_true,decide_false,Bool.false_eq_true,↓reduceIte] at cmp inc ⊢ <;>
    exact ((cmp.last trivial).trans inc).last trivial

private def suffixRow (w : ℕ) (a : Vector ℕ (2^m)) (n reads : ℕ) (h : reads+n = 2^m) :=
  row w (List.ofFn fun j : Fin n => a[reads+j.val]'(by omega))

private theorem suffix_cons (w : ℕ) (a : Vector ℕ (2^m)) (n reads : ℕ)
    (h : reads+(n+1) = 2^m) :
    suffixRow w a (n+1) reads h = record (mask w (a[reads]'(by omega))) ++
      suffixRow w a n (reads+1) (by omega) := by
  unfold suffixRow
  rw [List.ofFn_succ]
  have f : (fun j : Fin n => a[reads+j.succ.val]'(by omega)) =
      (fun j : Fin n => a[reads+1+j.val]'(by omega)) := by
    funext j
    simp only [Fin.val_succ,Nat.add_right_comm reads 1 j.val,Nat.add_assoc]
  rw [f]
  rfl

private theorem rest_run (a : Vector ℕ (2^m)) (fit : ∀ i : Fin (2^m), a[i.val] < 2^w)
    (n j : ℕ) (h : j+1+n = 2^m) (best : Fin (2^m)) (seen : best.val ≤ j) (l : Track) :
    let s := suffixRow w a n (j+1) h
    let out := (scanFrom a n (j+1) h best a[best.val]).1
    Path choiceStep Choice.live
      (.next s l (mask (width j) j) (mask (width j) best.val) (mask w a[best.val]))
      (restTime w j n)
      (.next [] (s.reverse ++ l) (mask m (2^m-1)) (mask m out.val) (mask w a[out.val])) := by
  induction n generalizing j best l with
  | zero =>
    have : j = 2^m-1 := by omega
    subst j
    rw [width_last]
    exact .nil _
  | succ n ih =>
    let i : Fin (2^m) := ⟨j+1,by omega⟩
    let t := suffixRow w a n (j+1+1) (by omega)
    let left := (record (mask w a[i.val])).reverse ++ l
    have go := one_run t l j best.val a[i.val] a[best.val] seen (fit i) (fit best)
    dsimp only at go ⊢
    rw [suffix_cons,List.reverse_append,List.append_assoc,restTime]
    have next := scanFrom.eq_def a (n+1) (j+1) h best a[best.val]
    by_cases lt : a[i.val] < a[best.val]
    · simp only [i] at lt
      simp only [i,lt,↓reduceIte] at next go
      simp only [next]
      exact go.trans (ih (j+1) (by omega) i le_rfl left)
    · simp only [i] at lt
      simp only [i,lt,↓reduceIte] at next go
      simp only [next]
      exact go.trans (ih (j+1) (by omega) best (by omega) left)

private theorem finish_run (l : Track) (i j v : List Bool) :
    Path choiceStep Choice.live (.next [] l i j v) (v.length+i.length+l.length+4)
      (.halt j l.reverse) := by
  have back (l s : Track) : Path choiceStep Choice.live (.rewind l s j) (l.length+1)
      (.halt j (l.reverse ++ s)) := by
    induction l generalizing s with
    | nil => exact .more trivial (.nil _)
    | cons x l ih =>
      rw [List.length_cons,List.reverse_cons,List.append_assoc]
      exact .more trivial (ih (x::s))
  have dropI (i : List Bool) : Path choiceStep Choice.live (.erase l i j) (i.length+1)
      (.rewind l [] j) := by
    induction i with
    | nil => exact .more trivial (.nil _)
    | cons x i ih => exact .more trivial ih
  have dropV (v : List Bool) : Path choiceStep Choice.live (.clear l i j v) (v.length+1)
      (.erase l i j) := by
    induction v with
    | nil => exact .more trivial (.nil _)
    | cons x v ih => exact .more trivial ih
  have r := back l []
  rw [List.append_nil] at r
  rw [show v.length+i.length+l.length+4 = (v.length+1+(i.length+1)+(l.length+1))+1 by omega]
  exact .more trivial (((dropV v).trans (dropI i)).trans r)

def choiceTime (m w : ℕ) := 2*w+2 + restTime w 0 (2^m-1) + (w+m+2^m*(w+1)+4)

private theorem restTime_eq (w j n : ℕ) :
    restTime w j n + j*(2*w+2*width j+5) + 2*2^width (j+n) =
      (j+n)*(2*w+2*width (j+n)+5) + 2*2^width j := by
  induction n generalizing j with
  | zero => simp [restTime]
  | succ n ih =>
    have step : (j+1)*(2*w+2*width (j+1)+5) + 2*2^width j =
        j*(2*w+2*width j+5) + (2*w+2*width j+5) + 2*2^width (j+1) := by
      have fit := (width_spec j).1
      rw [width,grown,Bool.toNat_true]
      split
      · rw [pow_succ,show 2^width j = j+1 by omega]; ring
      · ring
    rw [restTime,show j+(n+1) = j+1+n by omega]
    have tail := ih (j+1)
    omega

/-- Closed form for the actual clock, written additively to avoid
    truncated subtraction. Growing the index saves the short early scans. -/
theorem choiceTime_eq (m w : ℕ) :
    choiceTime m w + m = 2^m*(3*w+2*m+4) + w + 3 := by
  have h := restTime_eq w 0 (2^m-1)
  rw [Nat.zero_add,width_last,Nat.zero_mul,width,pow_zero] at h
  have e : (2^m-1)*(2*w+2*m+5) + (2*w+2*m+5) = 2^m*(2*w+2*m+5) := by
    rw [← Nat.succ_mul]
    exact congrArg (fun k : ℕ => k*(2*w+2*m+5)) (Nat.sub_add_cancel (Nat.two_pow_pos m))
  unfold choiceTime
  have total : 2^m*(3*w+2*m+4) + w + 3 + 2*2^m =
      2^m*(2*w+2*m+5) + 2^m*(w+1) + w + 3 := by ring
  rw [← e] at total
  omega

/-- An ascending scan from the row alone, including the initial read,
    cleanup and rewind. No nonempty index or positive width assumption. -/
theorem scan_run (a : Vector ℕ (2^m)) (fit : ∀ i : Fin (2^m), a[i.val] < 2^w) :
    let s := row w (List.ofFn fun i : Fin (2^m) => a[i.val])
    Path choiceStep Choice.live (.seed s [] []) (choiceTime m w)
      (.halt (mask m (Sweep.scan a).1.val) s) := by
  let n := 2^m-1
  have h : 1+n = 2^m := by unfold n; have := Nat.two_pow_pos m; omega
  let first : Fin (2^m) := ⟨0,Nat.two_pow_pos m⟩
  let xs := mask w a[first.val]
  let t := suffixRow w a n 1 h
  let s := row w (List.ofFn fun i : Fin (2^m) => a[i.val])
  have eq : s = record xs ++ t := by
    have e : s = suffixRow w a (2^m) 0 (by omega) := by simp [s,suffixRow]
    have g (k : ℕ) (hk : 0+k = 2^m) : suffixRow w a k 0 hk = s := by
      have : k = 2^m := by omega
      subst k; exact e.symm
    exact (g (n+1) (by omega)).symm.trans (suffix_cons w a n 0 (by omega))
  have start := (seed_run xs t [] []).last trivial
  rw [List.append_nil,show xs.length = w from List.length_ofFn,← eq] at start
  have mid := rest_run a fit n 0 h first le_rfl (record xs).reverse
  dsimp only at mid
  rw [← List.reverse_append,← eq] at mid
  have done := finish_run s.reverse (mask m (2^m-1)) (mask m (Sweep.scan a).1.val)
    (mask w a[(Sweep.scan a).1.val])
  simp only [mask,List.length_ofFn,List.length_reverse,List.reverse_reverse] at done
  have size : s.length = 2^m*(w+1) := by simp only [s,row_size,List.length_ofFn]
  rw [size] at done
  exact (start.trans mid).trans done

theorem choose_run (a : Vector ℕ (2^m)) (fit : ∀ i : Fin (2^m), a[i.val] < 2^w) :
    let s := row w (List.ofFn fun i : Fin (2^m) => a[i.val])
    Path choiceStep Choice.live (.seed s [] []) (choiceTime m w)
      (.halt (mask m (choose a).val) s) := by
  have p := scan_run a fit
  rw [scan_spec] at p
  exact p

#check choiceTime_eq
#print axioms choiceTime_eq
#check scan_run
#print axioms scan_run
#check choose_run
#print axioms choose_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
