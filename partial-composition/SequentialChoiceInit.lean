module
public import SequentialChoiceLoop

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion
open SequentialArithmetic (Path Op sub_exact value_lt value_cell cell_value scan_size)
variable {p q m k : ℕ}

/- Consume a low-first binary parameter by repeated in-place subtraction
   of one. Successful return scans append a unary mark; the underflow
   scan erases the exhausted parameter as it returns to the start. -/
inductive Unary where
  | go (c : Bool) (src left : List Bool) (out : List Unit)
  | back (underflow : Bool) (left src : List Bool) (out : List Unit)
  | halt (out : List Unit)

def Unary.live : Unary → Prop
  | .halt .. => False
  | _ => True

def unaryStep : Unary → Unary
  | .go c (x::s) a u =>
    let d := Op.sub.bit c x false
    .go d.2 s (d.1::a) u
  | .go c [] a u => .back c a [] u
  | .back b (d::a) s u => .back b a (if b then s else d::s) u
  | .back true [] [] u => .halt u
  | .back false [] s u => .go true s [] (()::u)
  | pc => pc

private theorem digit_run (xs a : List Bool) (c : Bool) (u : List Unit) :
    let r := SequentialArithmetic.scan .sub c xs []
    Path unaryStep Unary.live (.go c xs a u) (2*xs.length+1)
      (.back r.flag a (if r.flag then [] else r.out) u) := by
  induction xs generalizing a c with
  | nil => cases c <;> exact .more trivial (.nil _)
  | cons x xs ih =>
    let d := Op.sub.bit c x false
    let r := SequentialArithmetic.scan .sub d.2 xs []
    have next := (ih (d.1::a) d.2).last trivial
    change Path unaryStep Unary.live _ _ (unaryStep (.back r.flag (d.1::a)
      (if r.flag then [] else r.out) u)) at next
    change Path unaryStep Unary.live _ _ (.back r.flag a (if r.flag then [] else d.1::r.out) u)
    rw [List.length_cons,show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega]
    cases h : r.flag <;> rw [h] at next <;> exact .more trivial next

private theorem sub_one {x : ℕ} (fit : x < 2^p) :
    let r := SequentialArithmetic.scan .sub true (mask p x) []
    r.flag = decide (x = 0) ∧ (x ≠ 0 → r.out = mask p (x-1)) := by
  let r := SequentialArithmetic.scan .sub true (mask p x) []
  have sz : r.out.length = p := (scan_size _ _ _ _).1.trans List.length_ofFn
  have small := value_lt r.out
  rw [sz] at small
  have sub := sub_exact true (mask p x) [] (Nat.zero_le _)
  change SequentialArithmetic.value r.out + 0 + 1 =
    SequentialArithmetic.value (mask p x) + 2^(mask p x).length*r.flag.toNat at sub
  rw [show SequentialArithmetic.value (mask p x) = x from value_cell fit,
    show (mask p x).length = p from List.length_ofFn] at sub
  change r.flag = _ ∧ (_ → r.out = _)
  cases h : r.flag <;> rw [h] at sub <;> simp only [Bool.toNat_false,Bool.toNat_true,
    Nat.mul_zero,Nat.mul_one] at sub
  · have pos : x ≠ 0 := by omega
    refine ⟨by simp [pos],fun _ => ?_⟩
    have eq := cell_value r.out
    rw [sz,show SequentialArithmetic.value r.out = x-1 by omega] at eq
    exact eq.symm
  · have zero : x = 0 := by omega
    simp [zero]

private theorem unary_run (x : ℕ) (fit : x < 2^p) (u : List Unit) :
    Path unaryStep Unary.live (.go true (mask p x) [] u) ((x+1)*(2*p+2))
      (.halt (List.replicate x () ++ u)) := by
  induction x generalizing u with
  | zero =>
    have h := digit_run (mask p 0) [] true u
    dsimp only at h
    rw [show (mask p 0).length = p from List.length_ofFn,(sub_one fit).1] at h
    rw [Nat.one_mul]
    exact h.last trivial
  | succ x ih =>
    have h := digit_run (mask p (x+1)) [] true u
    obtain ⟨flag,diff⟩ := sub_one fit
    dsimp only at h
    rw [show (mask p (x+1)).length = p from List.length_ofFn,flag,diff (by omega)] at h
    have tail := ih (by omega) (()::u)
    rw [Nat.succ_mul,Nat.add_comm ((x+1)*(2*p+2)),List.replicate_add,List.append_assoc]
    exact (h.last trivial).trans tail

/- From the m marks, build exactly 2^m-1 places for zero records. A
   pass consumes one stack and pushes two marks per mark onto the other,
   followed by one additional mark. Swap their roles at the boundary.
   Then prepend the last record (one), followed by all the zero records.
   The k tape makes a round trip per word, writing two high zeros per
   mark before the low bit. It is erased on the last pass. -/
inductive SeedRow where
  | count (m k a : List Unit)
  | double (m k a b : List Unit)
  | extra (m k a b : List Unit)
  | write (d : Bool) (a k l : List Unit) (s : Track)
  | pair (d : Bool) (a k l : List Unit) (s : Track)
  | back (a l k : List Unit) (s : Track)
  | next (a k : List Unit) (s : Track)
  | clear (k : List Unit) (s : Track)
  | halt (s : Track)

def SeedRow.live : SeedRow → Prop
  | .halt .. => False
  | _ => True

def seedStep : SeedRow → SeedRow
  | .count (_::m) k a => .double m k a []
  | .double m k (_::a) b => .extra m k a (()::b)
  | .extra m k a b => .double m k a (()::b)
  | .double m k [] b => .count m k (()::b)
  | .count [] k a => .write true a k [] [none]
  | .write d a (_::k) l s => .pair d a k (()::l) (some false::s)
  | .pair d a k l s => .write d a k l (some false::s)
  | .write d a [] l s => .back a l [] (some d::s)
  | .back a (_::l) k s => .back a l (()::k) s
  | .back a [] k s => .next a k s
  | .next (_::a) k s => .write false a k [] (none::s)
  | .next [] k s => .clear k s
  | .clear (_::k) s => .clear k s
  | .clear [] s => .halt s
  | .halt s => .halt s

private theorem double_run (f u : List Unit) (n j : ℕ) :
    Path seedStep SeedRow.live (.double f u (List.replicate n ()) (List.replicate j ()))
      (2*n+1) (.count f u (List.replicate (j+2*n+1) ())) := by
  induction n generalizing j with
  | zero => rw [Nat.mul_zero,Nat.add_zero,List.replicate_succ]; exact .more trivial (.nil _)
  | succ n ih =>
    rw [List.replicate_succ,show j+2*(n+1)+1 = (j+2)+2*n+1 by omega,
      show 2*(n+1)+1 = 2*n+1+1+1 by omega]
    have next := ih (j+2)
    rw [List.replicate_succ (n := j+1),List.replicate_succ (n := j)] at next
    exact .more trivial (.more trivial next)

private theorem count_run (m : ℕ) (f u : List Unit) :
    Path seedStep SeedRow.live (.count (List.replicate m () ++ f) u []) (2*(2^m-1))
      (.count f u (List.replicate (2^m-1) ())) := by
  induction m generalizing f with
  | zero => exact .nil _
  | succ m ih =>
    have step := double_run f u (2^m-1) 0
    have pos := Nat.two_pow_pos m
    rw [show 0+2*(2^m-1)+1 = 2^(m+1)-1 by rw [pow_succ]; omega] at step
    rw [List.replicate_add,List.append_assoc,
      show 2*(2^(m+1)-1) = 2*(2^m-1)+1+(2*(2^m-1)+1) by rw [pow_succ]; omega]
    exact ((ih (()::f)).last trivial).trans step

private theorem write_run (d : Bool) (a l : List Unit) (s : Track) (k : ℕ) :
    Path seedStep SeedRow.live (.write d a (List.replicate k ()) l s) (3*k+1)
      (.back a l (List.replicate k ()) (some d :: (List.replicate (2*k) (some false) ++ s))) := by
  induction k generalizing l s with
  | zero => exact .more trivial (.nil _)
  | succ k ih =>
    rw [List.replicate_succ,show 2*(k+1) = 2*k+2 by omega,List.replicate_add,
      List.append_assoc,show 3*(k+1)+1 = 3*k+1+1+1+1 by omega]
    exact .more trivial (.more trivial ((ih (()::l) (some false::some false::s)).last trivial))

private theorem zero_bits (w : ℕ) : (mask w 0).map some = List.replicate w (some false) := by
  apply List.ext_getElem
  · simp [mask]
  · intro j _ _; simp [mask]

private theorem write_record (d : Bool) (a : List Unit) (s : Track) (k : ℕ) :
    Path seedStep SeedRow.live (.write d a (List.replicate k ()) [] (none::s)) (3*k+2)
      (.next a (List.replicate k ()) (record (mask (2*k+1) d.toNat) ++ s)) := by
  have eq : mask (2*k+1) d.toNat = d :: mask (2*k) 0 := by
    have split (x : ℕ) : mask (2*k+1) x = x.testBit 0 :: mask (2*k) (x/2) := by
      simp [mask,List.ofFn_succ,Nat.testBit_succ]
    rw [split]; cases d <;> rfl
  rw [eq,record,List.map_cons,zero_bits,List.cons_append,List.cons_append,List.append_assoc]
  exact (write_run d a [] (none::s) k).last trivial

private theorem zeros_run (k n : ℕ) (s : Track) :
    Path seedStep SeedRow.live (.next (List.replicate n ()) (List.replicate k ()) s)
      (n*(3*k+3)) (.next [] (List.replicate k ()) (row (2*k+1) (List.replicate n 0) ++ s)) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_mul]; exact .nil _
  | succ n ih =>
    rw [List.replicate_succ,List.replicate_add,row_append,List.append_assoc,Nat.succ_mul,
      Nat.add_comm (n*(3*k+3))]
    rw [show row (2*k+1) (List.replicate 1 0) = record (mask (2*k+1) 0) by simp [row]]
    have step := write_record false (List.replicate n ()) s k
    exact (Path.more (s := SeedRow.next (()::List.replicate n ()) (List.replicate k ()) s)
      trivial step).trans (ih (record (mask (2*k+1) 0) ++ s))

private theorem erase_run (u : List Unit) (s : Track) :
    Path seedStep SeedRow.live (.clear u s) (u.length+1) (.halt s) := by
  induction u with
  | nil => exact .more trivial (.nil _)
  | cons x u ih => exact .more trivial ih

private theorem initial_row (m k : ℕ) :
    loopRow (2*k+1) (run m 0).1 =
      row (2*k+1) (List.replicate (2^m-1) 0) ++ record (mask (2*k+1) 1) := by
  have last (n : ℕ) : (List.ofFn fun i : Fin (n+1) => if i.val = n then 1 else 0) =
      List.replicate n 0 ++ [1] := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ,List.replicate_succ]
      simp only [Fin.val_zero,Fin.val_succ,Nat.zero_ne_add_one,↓reduceIte,Nat.succ.injEq,
        ih,List.cons_append]
  have eq (n : ℕ) (pos : 0 < n) : (List.ofFn fun i : Fin n => if i.val = n-1 then 1 else 0) =
      List.replicate (n-1) 0 ++ [1] := by
    cases n with
    | zero => omega
    | succ n => exact last n
  simp only [loopRow,run,Vector.getElem_ofFn,eq _ (Nat.two_pow_pos m),row_append]
  simp [row]

def seedTime (m k : ℕ) := 2*(2^m-1) + 2^m*(3*k+3) + k+2

/-- No allocation or row supplied: the two input stacks contain only m
    and k marks. The terminal tape has the lone one at index 2^m-1. -/
theorem seed_run (m k : ℕ) :
    Path seedStep SeedRow.live (.count (List.replicate m ()) (List.replicate k ()) [])
      (seedTime m k) (.halt (loopRow (2*k+1) (run m 0).1)) := by
  let n := 2^m-1
  let s := record (mask (2*k+1) 1)
  let dest := row (2*k+1) (List.replicate n 0) ++ s
  have a := count_run m [] (List.replicate k ())
  rw [List.append_nil] at a
  have b := write_record true (List.replicate n ()) [] k
  rw [List.append_nil] at b
  have c := zeros_run k n s
  have d := erase_run (List.replicate k ()) dest
  rw [List.length_replicate] at d
  have cost : seedTime m k = 2*(2^m-1)+1 + (3*k+2) + n*(3*k+3) + 1 + (k+1) := by
    have h : 2^m*(3*k+3) = n*(3*k+3)+(3*k+3) := by
      rw [← Nat.succ_mul,show Nat.succ n = 2^m by unfold n; have := Nat.two_pow_pos m; omega]
    rw [seedTime,h]; omega
  rw [initial_row,cost]
  exact ((((a.last trivial).trans b).trans c).last trivial).trans d

/-- Binary m and k are consumed, not treated as machine-width constants. -/
inductive Init where
  | readM (k : List Bool) (pc : Unary)
  | readK (m : List Unit) (pc : Unary)
  | make (pc : SeedRow)

def Init.live : Init → Prop
  | .make pc => pc.live
  | _ => True

def initStep : Init → Init
  | .readM ys (.halt f) => .readK f (.go true ys [] [])
  | .readM ys pc => .readM ys (unaryStep pc)
  | .readK f (.halt u) => .make (.count f u [])
  | .readK f pc => .readK f (unaryStep pc)
  | .make pc => .make (seedStep pc)

def initStart (xs ys : List Bool) : Init := .readM ys (.go true xs [] [])

def initTime (p q m k : ℕ) := (m+1)*(2*p+2)+1 + ((k+1)*(2*q+2))+1 + seedTime m k

/-- From two low-first words of arbitrary fitting widths, including empty
    words for zero. All parameter tracks and unary scratch are consumed. -/
theorem init_run (hm : m < 2^p) (hk : k < 2^q) :
    Path initStep Init.live (initStart (mask p m) (mask q k)) (initTime p q m k)
      (.make (.halt (loopRow (2*k+1) (run m 0).1))) := by
  have a := unary_run m hm []
  have b := unary_run k hk []
  rw [List.append_nil] at a b
  have r : Path initStep Init.live _ _ _ := a.lift (.readM (mask q k)) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have s : Path initStep Init.live _ _ _ := b.lift (.readK (List.replicate m ())) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have t : Path initStep Init.live _ _ _ := (seed_run m k).lift Init.make (by
    intro pc live; exact ⟨live,rfl⟩)
  exact (((r.last trivial).trans s).last trivial).trans t

#check seed_run
#print axioms seed_run
#check init_run
#print axioms init_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
