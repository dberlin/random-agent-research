module
public import SequentialBank

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
namespace SequentialArithmetic

open SequentialBank

variable {N w n x y : ℕ}

abbrev Bits := List Bool

/-- Numeric interpretation only. The programs below operate on individual
    bits; the clock is observed, never tested. -/
def value : Bits → ℕ
  | [] => 0
  | b::bs => b.toNat + 2*value bs

theorem value_lt (bs : Bits) : value bs < 2^bs.length := by
  induction bs with
  | nil => exact Nat.zero_lt_one
  | cons b bs ih =>
    rw [value,List.length_cons,pow_succ]
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

private theorem splitCell (w x : ℕ) :
    cellBits (w+1) x = x.testBit 0 :: cellBits w (x/2) := by
  simp [cellBits,List.ofFn_succ,Nat.testBit_succ]

theorem cell_value (bs : Bits) : cellBits bs.length (value bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,splitCell,value,Nat.testBit_zero,
      show (b.toNat+2*value bs)/2 = value bs by
        cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega,ih]
    cases b <;> simp [Nat.add_mul_mod_self_left]

theorem value_cell (h : x < 2^w) : value (cellBits w x) = x := by
  induction w generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    subst x; rfl
  | succ w ih =>
    have small : x/2 < 2^w := by rw [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]; exact h
    have bit : (x.testBit 0).toNat = x%2 := by
      rw [Nat.testBit_zero]; by_cases e : x%2 = 1
      · simp [e]
      · simp [show x%2 = 0 by omega]
    rw [splitCell,value,ih small,bit,Nat.mod_add_div]

private theorem len (w x : ℕ) : (cellBits w x).length = w := by simp [cellBits]

/- A synchronous sweep over two read-only tracks and one output track.
   `add b` gates the second addend with a single control bit. `sub` returns
   the final borrow as well as the difference. `clear` initializes scratch.
   The first track determines the width; a blank on the second means zero. -/
inductive Op where
  | add (enable : Bool)
  | sub
  | clear

def Op.bit (op : Op) (c x y : Bool) : Bool × Bool :=
  match op with
  | .add b =>
    let a := b && y
    ((x ^^ a) ^^ c, (x && a) || ((x ^^ a) && c))
  | .sub => ((x ^^ y) ^^ c, (!x && y) || (!(x ^^ y) && c))
  | .clear => (false,false)

structure Result where
  out : Bits
  flag : Bool
  ticks : ℕ

/-- A round trip, one simultaneous read/write/move per transition, one
    turn and one stop. The return pass leaves the low bit under the head. -/
def scan (op : Op) : Bool → Bits → Bits → Result
  | c, [], _ => ⟨[],c,2⟩
  | c, x::xs, ys =>
    let d := op.bit c x (ys.headD false)
    let r := scan op d.2 xs ys.tail
    ⟨d.1::r.out,r.flag,r.ticks+2⟩

/-- The three symbols just left of the heads. `none` is physical blank. -/
structure Column where
  x : Bool
  y : Option Bool
  z : Bool

inductive PC where
  | go (c : Bool) (xs ys : Bits) (left : List Column)
  | back (c : Bool) (xs ys : Bits) (left : List Column) (zs : Bits)
  | halt (c : Bool) (xs ys zs : Bits)

def restore (y : Option Bool) (ys : Bits) : Bits :=
  match y with
  | none => ys
  | some b => b::ys

def step (op : Op) : PC → PC
  | .go c [] ys ls => .back c [] ys ls []
  | .go c (x::xs) ys ls =>
    let d := op.bit c x (ys.headD false)
    .go d.2 xs ys.tail (⟨x,ys.head?,d.1⟩::ls)
  | .back c xs ys (d::ls) zs => .back c (d.x::xs) (restore d.y ys) ls (d.z::zs)
  | .back c xs ys [] zs => .halt c xs ys zs
  | .halt c xs ys zs => .halt c xs ys zs

/-- A path can stop for composition, but cannot count idle steps after
    reaching a terminal control state. -/
inductive Path {α : Type} (f : α → α) (live : α → Prop) : α → ℕ → α → Prop where
  | nil (s) : Path f live s 0 s
  | more {s t n} (h : live s) (rest : Path f live (f s) n t) : Path f live s (n+1) t

namespace Path

variable {α β : Type} {f : α → α} {live : α → Prop} {a b c : α} {m : ℕ}

theorem trans (h : Path f live a n b) (t : Path f live b m c) : Path f live a (n+m) c := by
  induction h with
  | nil => rw [Nat.zero_add]; exact t
  | more l _ ih => rw [Nat.succ_add]; exact .more l (ih t)

theorem last (h : Path f live a n b) (l : live b) : Path f live a (n+1) (f b) :=
  h.trans (.more l (.nil _))

theorem lift {g : β → β} {active : β → Prop} (h : Path f live a n b)
    (k : α → β) (compat : ∀ s, live s → active (k s) ∧ g (k s) = k (f s)) :
    Path g active (k a) n (k b) := by
  induction h with
  | nil => exact .nil _
  | more l _ ih =>
    refine .more (compat _ l).1 ?_
    rw [(compat _ l).2]
    exact ih

theorem unique {d : α} (h : Path f live a n b) (t : Path f live a m d)
    (done : ¬ live b) (stop : ¬ live d) : n = m ∧ b = d := by
  induction h generalizing m with
  | nil =>
    cases t with
    | nil => exact ⟨rfl,rfl⟩
    | more l _ => exact (done l).elim
  | more l _ ih =>
    cases t with
    | nil => exact (stop l).elim
    | more _ p =>
      obtain ⟨rfl,rfl⟩ := ih p done
      exact ⟨rfl,rfl⟩

end Path

def PC.live : PC → Prop
  | .halt .. => False
  | _ => True

private theorem sweep (op : Op) (c : Bool) (xs ys : Bits) (ls : List Column) :
    let r := scan op c xs ys
    Path (step op) PC.live (.go c xs ys ls) (2*xs.length+1) (.back r.flag xs ys ls r.out) := by
  induction xs generalizing c ys ls with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih =>
    have pop : restore ys.head? ys.tail = ys := by cases ys <;> rfl
    let d := op.bit c x (ys.headD false)
    have back := (ih d.2 ys.tail (⟨x,ys.head?,d.1⟩::ls)).last trivial
    rw [step,pop] at back
    rw [List.length_cons,show 2*(xs.length+1)+1 = (2*xs.length+1)+1+1 by omega]
    exact .more trivial back

theorem scan_size (op : Op) (c : Bool) (xs ys : Bits) :
    (scan op c xs ys).out.length = xs.length ∧
      (scan op c xs ys).ticks = 2*xs.length+2 := by
  induction xs generalizing c ys with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨size,time⟩ := ih (op.bit c x (ys.headD false)).2 ys.tail
    simp only [scan,List.length_cons,size,time,Nat.mul_succ,Nat.add_assoc,and_self]

theorem scan_run (op : Op) (c : Bool) (xs ys : Bits) :
    let r := scan op c xs ys
    Path (step op) PC.live (.go c xs ys []) r.ticks (.halt r.flag xs ys r.out) := by
  dsimp only
  rw [(scan_size op c xs ys).2]
  exact (sweep op c xs ys []).last trivial

private theorem splitValue (ys : Bits) :
    value ys = (ys.headD false).toNat + 2*value ys.tail := by cases ys <;> rfl

theorem add_exact (b c : Bool) (xs ys : Bits) (fit : ys.length ≤ xs.length) :
    let r := scan (.add b) c xs ys
    value r.out + 2^xs.length*r.flag.toNat = value xs + b.toNat*value ys + c.toNat := by
  induction xs generalizing c ys with
  | nil =>
    have : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst ys; simp [scan,value]
  | cons x xs ih =>
    let d := (Op.add b).bit c x (ys.headD false)
    have digit : d.1.toNat + 2*d.2.toNat =
        x.toNat + b.toNat*(ys.headD false).toNat + c.toNat := by
      unfold d; cases b <;> cases c <;> cases x <;> cases ys.headD false <;> rfl
    have tail := ih d.2 ys.tail (by simp only [List.length_tail]; simp only [List.length_cons] at fit; omega)
    let r := scan (.add b) d.2 xs ys.tail
    change value (d.1::r.out) + 2^(xs.length+1)*r.flag.toNat = _
    rw [value,value,splitValue ys,Nat.mul_add,Nat.mul_left_comm b.toNat 2,pow_succ,
      Nat.mul_comm (2^xs.length) 2,Nat.mul_assoc]
    change value r.out + 2^xs.length*r.flag.toNat = _ at tail
    omega

theorem sub_exact (c : Bool) (xs ys : Bits) (fit : ys.length ≤ xs.length) :
    let r := scan .sub c xs ys
    value r.out + value ys + c.toNat = value xs + 2^xs.length*r.flag.toNat := by
  induction xs generalizing c ys with
  | nil =>
    have : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using fit)
    subst ys; simp [scan,value]
  | cons x xs ih =>
    let d := Op.sub.bit c x (ys.headD false)
    have digit : d.1.toNat + (ys.headD false).toNat + c.toNat =
        x.toNat + 2*d.2.toNat := by
      unfold d; cases c <;> cases x <;> cases ys.headD false <;> rfl
    have tail := ih d.2 ys.tail (by simp only [List.length_tail]; simp only [List.length_cons] at fit; omega)
    let r := scan .sub d.2 xs ys.tail
    change value (d.1::r.out) + value ys + c.toNat = value (x::xs) + 2^(xs.length+1)*r.flag.toNat
    rw [value,value,splitValue ys,pow_succ,Nat.mul_comm (2^xs.length) 2,Nat.mul_assoc]
    change value r.out + _ + _ = value xs + 2^xs.length*r.flag.toNat at tail
    omega

theorem borrow (xs ys : Bits) (fit : ys.length ≤ xs.length) :
    (scan .sub false xs ys).flag = true ↔ value xs < value ys := by
  have h := sub_exact false xs ys fit
  have bound := value_lt (scan .sub false xs ys).out
  rw [(scan_size _ _ _ _).1] at bound
  dsimp only [Bool.toNat_false] at h
  cases flag : (scan .sub false xs ys).flag <;> rw [flag] at h <;>
    simp only [Bool.toNat_false,Bool.toNat_true,Nat.mul_zero,Nat.mul_one] at h <;>
    simp only [Bool.false_eq_true,false_iff,true_iff] <;> omega

theorem add_fits (b c : Bool) (xs ys : Bits) (fit : ys.length ≤ xs.length)
    (room : value xs + b.toNat*value ys + c.toNat < 2^xs.length) :
    let r := scan (.add b) c xs ys
    r.flag = false ∧ value r.out = value xs + b.toNat*value ys + c.toNat := by
  have h := add_exact b c xs ys fit
  dsimp only at h ⊢
  cases flag : (scan (.add b) c xs ys).flag <;> rw [flag] at h
  · simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at h
    exact ⟨rfl,h⟩
  · simp only [Bool.toNat_true,Nat.mul_one] at h
    omega

/-- Non-wrapping subtraction for the reverse decoder's backwards cursor. -/
theorem subtract (hx : x < 2^w) (hy : y ≤ x) :
    scan .sub false (cellBits w x) (cellBits w y) =
      ⟨cellBits w (x-y),false,2*w+2⟩ := by
  let xs := cellBits w x
  let ys := cellBits w y
  have fit : ys.length ≤ xs.length := by rw [len,len]
  have hf := borrow xs ys fit
  have h := sub_exact false xs ys fit
  have no : (scan .sub false xs ys).flag = false := by
    rw [Bool.eq_false_iff,Ne,hf,value_cell hx,value_cell (hy.trans_lt hx)]
    omega
  dsimp only at h
  rw [no,value_cell hx,value_cell (hy.trans_lt hx)] at h
  simp only [Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at h
  have id := cell_value (scan .sub false xs ys).out
  obtain ⟨size,time⟩ := scan_size .sub false xs ys
  rw [size,len,show value (scan .sub false xs ys).out = x-y by omega] at id
  rw [len] at time
  change Result.mk (scan .sub false xs ys).out (scan .sub false xs ys).flag
    (scan .sub false xs ys).ticks = _
  rw [← id,no,time]

private theorem clear (ys : Bits) : value (scan .clear false ys []).out = 0 := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    change value (false::(scan .clear false ys []).out) = 0
    rw [value,ih]; rfl

/-- Walk right to the end of the multiplier, initialize a zero register
    as wide as the multiplicand, then return one bit at a time. Each
    return shifts the register by writing a new low zero and runs one
    gated add on alternating work tracks. The register grows by one
    cell, so no old suffix needs to be erased. Outside the sweeps, pay
    entry and exit for the clear sweep, and per digit a right move, a
    return move with shift, and the transfer after addition. -/
def product : Bits → Bits → Bits × ℕ
  | [], ys =>
    let z := scan .clear false ys []
    (z.out,z.ticks+2)
  | b::bs, ys =>
    let p := product bs ys
    let a := scan (.add b) false (false::p.1) ys
    (a.out,p.2+3+a.ticks)

inductive MulPC where
  | right (ls xs ys : Bits)
  | init (ls : Bits) (pc : PC)
  | left (ls xs ys acc : Bits)
  | add (ls xs : Bits) (b : Bool) (pc : PC)

def MulPC.live : MulPC → Prop
  | .left [] .. => False
  | _ => True

def mulStep : MulPC → MulPC
  | .right ls (x::xs) ys => .right (x::ls) xs ys
  | .right ls [] ys => .init ls (.go false ys [] [])
  | .init ls (.halt _ ys _ zs) => .left ls [] ys zs
  | .init ls pc => .init ls (step .clear pc)
  | .left (x::ls) xs ys acc => .add ls (x::xs) x (.go false (false::acc) ys [])
  | .left [] xs ys acc => .left [] xs ys acc
  | .add ls xs _ (.halt _ _ ys zs) => .left ls xs ys zs
  | .add ls xs b pc => .add ls xs b (step (.add b) pc)

theorem product_run (xs ys ls : Bits) :
    let p := product xs ys
    Path mulStep MulPC.live (.right ls xs ys) p.2 (.left ls xs ys p.1) := by
  induction xs generalizing ls with
  | nil =>
    have h : Path mulStep MulPC.live _ _ _ :=
      (scan_run .clear false ys []).lift (.init ls) (by
        intro s l; cases s <;> first | exact ⟨trivial,rfl⟩ | exact l.elim)
    exact .more trivial (h.last trivial)
  | cons b xs ih =>
    let p := product xs ys
    have h : Path mulStep MulPC.live _ _ _ :=
      (scan_run (.add b) false (false::p.1) ys).lift (.add ls (b::xs) b) (by
        intro s l; cases s <;> first | exact ⟨trivial,rfl⟩ | exact l.elim)
    have walk := (ih (b::ls)).last trivial
    dsimp only [product]
    rw [show (product xs ys).2+3+(scan (.add b) false (false::p.1) ys).ticks =
      ((p.2+1)+(scan (.add b) false (false::p.1) ys).ticks+1)+1 by unfold p; omega]
    exact .more trivial ((walk.trans h).last trivial)

def mulCost (m n : ℕ) := 2*n+4+m*(m+2*n+6)

theorem product_spec (xs ys : Bits) :
    let r := product xs ys
    r.1.length = xs.length+ys.length ∧ value r.1 = value xs * value ys ∧
      r.2 = mulCost xs.length ys.length := by
  induction xs with
  | nil =>
    simp only [product,clear,value,List.length_nil,Nat.zero_mul,Nat.zero_add,mulCost,
      (scan_size .clear false ys []).1,(scan_size .clear false ys []).2,Nat.add_zero,and_self]
  | cons b xs ih =>
    let p := product xs ys
    have size : p.1.length = xs.length+ys.length := ih.1
    have val : value p.1 = value xs * value ys := ih.2.1
    have time : p.2 = mulCost xs.length ys.length := ih.2.2
    have eq : value (false::p.1) + b.toNat*value ys + false.toNat =
        value (b::xs)*value ys := by
      rw [value,value,val,Bool.toNat_false]; ring
    have bound : value (b::xs)*value ys < 2^(b::xs).length * 2^ys.length :=
      Nat.mul_lt_mul_of_lt_of_le (value_lt _) (value_lt _).le (Nat.two_pow_pos _)
    rw [← pow_add,List.length_cons] at bound
    have add := add_fits b false (false::p.1) ys (by rw [List.length_cons,size]; omega)
      (by rw [eq,List.length_cons,size,show xs.length+ys.length+1 = xs.length+1+ys.length by omega]
          exact bound)
    obtain ⟨width,cost⟩ := scan_size (.add b) false (false::p.1) ys
    rw [List.length_cons,size] at width cost
    change (scan _ _ (false::p.1) ys).out.length = _ ∧
      value (scan (.add b) false (false::p.1) ys).out = _ ∧
      p.2+3+(scan (.add b) false (false::p.1) ys).ticks = _
    rw [width,add.2,eq,time,cost,List.length_cons]
    exact ⟨by omega,rfl,by unfold mulCost; ring⟩

theorem multiply (hx : x < 2^w) (hy : y < 2^n) :
    product (cellBits w x) (cellBits n y) = (cellBits (w+n) (x*y),mulCost w n) := by
  obtain ⟨size,val,time⟩ := product_spec (cellBits w x) (cellBits n y)
  rw [len,len] at size time
  rw [value_cell hx,value_cell hy] at val
  have id := cell_value (product (cellBits w x) (cellBits n y)).1
  rw [size,val] at id
  rw [id,← time]

/-- Guard a logical index, then produce its physical half-open bit
    interval. No natural-number index, product, width or bound is read
    by the program; an out-of-range request takes only the borrow sweep
    and one branch. -/
def address (idx limit stride : Bits) : Option (Bits × Bits) × ℕ :=
  let g := scan .sub false idx limit
  if g.flag then
    let p := product idx stride
    let e := scan (.add true) false p.1 stride
    (some (p.1,e.out),g.ticks+1+p.2+1+e.ticks+1)
  else (none,g.ticks+1)

inductive AddrPC where
  | guard (stride : Bits) (pc : PC)
  | mul (pc : MulPC)
  | finish (pc : PC)
  | done (out : Option (Bits × Bits))

def AddrPC.live : AddrPC → Prop
  | .done _ => False
  | _ => True

def addrStep : AddrPC → AddrPC
  | .guard stride (.halt b xs _ _) =>
    if b then .mul (.right [] xs stride) else .done none
  | .guard stride pc => .guard stride (step .sub pc)
  | .mul (.left [] _ ys zs) => .finish (.go false zs ys [])
  | .mul pc => .mul (mulStep pc)
  | .finish (.halt _ xs _ zs) => .done (some (xs,zs))
  | .finish pc => .finish (step (.add true) pc)
  | .done out => .done out

theorem address_run (idx limit stride : Bits) :
    let r := address idx limit stride
    Path addrStep AddrPC.live (.guard stride (.go false idx limit [])) r.2 (.done r.1) := by
  have g : Path addrStep AddrPC.live _ _ _ :=
    (scan_run .sub false idx limit).lift (.guard stride) (by
      intro s l; cases s <;> first | exact ⟨trivial,rfl⟩ | exact l.elim)
  have branch := g.last trivial
  dsimp only [address]
  rw [addrStep] at branch
  split
  next ok =>
    rw [ite_eq_left ok] at branch
    have m : Path addrStep AddrPC.live _ _ _ :=
      (product_run idx stride []).lift .mul (by
        intro s l
        cases s with
        | left ls _ _ _ => cases ls with
          | nil => exact l.elim
          | cons => exact ⟨trivial,rfl⟩
        | _ => exact ⟨trivial,rfl⟩)
    have e : Path addrStep AddrPC.live _ _ _ :=
      (scan_run (.add true) false (product idx stride).1 stride).lift .finish (by
        intro s l; cases s <;> first | exact ⟨trivial,rfl⟩ | exact l.elim)
    exact (((branch.trans m).last trivial).trans e).last trivial
  next bad =>
    rw [ite_eq_right bad] at branch
    exact branch

def addrCost (w : ℕ) := 2*w+3+mulCost w w+1+(2*(w+w)+2)+1

theorem addrCost_eq (w : ℕ) : addrCost w = 3*w^2 + 14*w + 11 := by
  unfold addrCost mulCost
  ring

theorem address_spec (a : Tape) {i : ℕ} (hi : i < 2^w)
    (hl : a.limit < 2^w) (hw : a.width < 2^w) :
    address (cellBits w i) (cellBits w a.limit) (cellBits w a.width) =
      if i < a.limit then
        (some (cellBits (w+w) (i*a.width),cellBits (w+w) ((i+1)*a.width)),addrCost w)
      else (none,2*w+3) := by
  have guard := borrow (cellBits w i) (cellBits w a.limit) (by rw [len,len])
  rw [value_cell hi,value_cell hl] at guard
  have time := (scan_size .sub false (cellBits w i) (cellBits w a.limit)).2
  rw [len] at time
  dsimp only [address]
  simp only [guard,time]
  split
  next ok =>
    let xs := cellBits (w+w) (i*a.width)
    let ys := cellBits w a.width
    have room := offset_fit a hl hw ok
    have first : i*a.width < 2^(w+w) := by rw [Nat.succ_mul] at room; omega
    have eq : value xs + true.toNat*value ys + false.toNat = (i+1)*a.width := by
      rw [value_cell first,value_cell hw,Nat.succ_mul]; simp
    have add := add_fits true false xs ys (by rw [len,len]; omega)
      (by rw [eq,len]; exact room)
    have id := cell_value (scan (.add true) false xs ys).out
    obtain ⟨size,cost⟩ := scan_size (.add true) false xs ys
    rw [size,len,add.2,eq] at id
    rw [len] at cost
    rw [multiply hi hw,id,cost]
    rfl
  · rfl

/-- The encoding of the three registers on entry, not an instruction
    which loads a natural number into the machine. -/
def entry (w : ℕ) (a : Tape) (i : ℕ) : AddrPC :=
  .guard (cellBits w a.width) (.go false (cellBits w i) (cellBits w a.limit) [])

def interval (w : ℕ) (a : Tape) (i : ℕ) : Bits × Bits :=
  (cellBits (w+w) (i*a.width),cellBits (w+w) ((i+1)*a.width))

/-- Exact terminal behavior, including the rejection cost and uniqueness
    among all paths in the bit transition system. -/
theorem address_iff (a : Tape) {i : ℕ} (hi : i < 2^w)
    (hl : a.limit < 2^w) (hw : a.width < 2^w) (t : ℕ) (u : Option (Bits × Bits)) :
    Path addrStep AddrPC.live (entry w a i) t (.done u) ↔
      (u,t) = if i < a.limit then (some (interval w a i),addrCost w) else (none,2*w+3) := by
  rw [show (if i < a.limit then (some (interval w a i),addrCost w) else (none,2*w+3)) =
      address (cellBits w i) (cellBits w a.limit) (cellBits w a.width) from
      (address_spec a hi hl hw).symm]
  have run := address_run (cellBits w i) (cellBits w a.limit) (cellBits w a.width)
  constructor
  · intro p
    obtain ⟨ht,hu⟩ := p.unique run (fun h => h) (fun h => h)
    exact Prod.ext (AddrPC.done.inj hu) ht
  · intro h
    obtain ⟨hu,ht⟩ := Prod.mk.inj h
    rw [hu,ht]
    exact run

def drive (s : Book) (e : Event) : Tape :=
  if e.isBank then s.drives.bank else s.drives.input

/-- Composition boundary: the two produced bit strings specify exactly
    the skip and sample counts in the already verified home-to-home walk.
    `value` here is a representation relation, not part of the program. -/
def Realized (s : Book) (e : Event) : Prop :=
  let a := drive s e
  let z := interval s.width a e.addr
  Path addrStep AddrPC.live (entry s.width a e.addr) (addrCost s.width) (.done (some z)) ∧
    value z.1 = e.addr*a.width ∧ value z.2 = (e.addr+1)*a.width ∧
    Walk (value z.1) (value z.2-value z.1) [] a.bits
      (e.reply.1,e.reply.2-2) [] a.bits

theorem realize {s : Book} {e : Event} (valid : e.Valid s)
    (hl : (drive s e).limit < 2^s.width) (hw : (drive s e).width < 2^s.width) :
    Realized s e := by
  let a := drive s e
  have hit : ∃ v, a.Hit e.addr v e.reply := by
    unfold Event.Valid at valid
    unfold a drive
    split
    next h => rw [ite_eq_left h] at valid; exact ⟨_,valid⟩
    next h => rw [ite_eq_right h] at valid; exact ⟨_,valid⟩
  obtain ⟨v,hi,eq,walk⟩ := hit
  have stop := offset_fit a hl hw hi
  have start : e.addr*a.width < 2^(s.width+s.width) := by rw [Nat.succ_mul] at stop; omega
  refine ⟨(address_iff a (hi.trans hl) hl hw _ _).mpr (by rw [ite_eq_left hi]),
    value_cell start,value_cell stop,?_⟩
  dsimp only [interval]
  rw [value_cell start,value_cell stop,Nat.succ_mul,Nat.add_sub_cancel_left,eq]
  exact walk

/-- Sum only the arithmetic component on the observed requests. The
    event log and the encodings in this observation are not machine input. -/
def charge (s : Book) (es : List Event) :=
  (es.map fun e =>
    let a := drive s e
    (address (cellBits s.width e.addr) (cellBits s.width a.limit)
      (cellBits s.width a.width)).2).sum

private theorem charge_eq (s : Book) (es : List Event)
    (safe : ∀ e ∈ es, let a := drive s e
                      e.addr < a.limit ∧ a.limit < 2^s.width ∧ a.width < 2^s.width) :
    charge s es = es.length*addrCost s.width := by
  induction es with
  | nil => simp [charge]
  | cons e es ih =>
    obtain ⟨hi,hl,hw⟩ := safe e (by simp)
    have tail := ih fun z hz => safe z (List.mem_cons_of_mem _ hz)
    unfold charge at tail ⊢
    rw [List.map_cons,List.sum_cons,tail,List.length_cons,Nat.succ_mul]
    dsimp only
    rw [address_spec (drive s e) (hi.trans hl) hl hw,ite_eq_left hi]
    exact Nat.add_comm _ _

private theorem count {α : Type} (o : Play α) : o.log.length = o.words+o.bits := by
  unfold Play.words Play.bits
  generalize o.log = es
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : e.isBank <;> simp only [List.length_cons,List.countP_cons,h,Bool.not_false,
      Bool.not_true,Bool.false_eq_true,↓reduceIte] <;> omega

private theorem price_bound {d : ℕ} (hd : 0 < d) (hw : w ≤ 4097*d) :
    addrCost w ≤ 2^26*d^2 := by
  have h : w*w ≤ (4097*4097)*d^2 := (Nat.mul_le_mul hw hw).trans_eq (by ring)
  have := Nat.le_self_pow (by decide : 2 ≠ 0) d
  rw [show addrCost w = 3*(w*w)+14*w+11 by unfold addrCost mulCost; ring]
  omega

/-- Every probe made by the actual generated controller has a bit-level
    arithmetic path feeding its `Walk`. Count all such paths, including
    the input-bit probes with stride one. A malformed input costs zero
    address steps; no bound on its length is assumed. -/
theorem generated_arithmetic (large : 16 ≤ depth N) (xs : Bits) :
    let m := WriterCharge.make N
    let s := source N xs m.rev.reverse
    let o := SequentialBank.binary large xs (flatBits s.width s.bank)
    (∀ e ∈ o.log, Realized s e) ∧
      charge s o.log = (if xs.length = indexBits N (plan N) then
        (s.bank.length+xs.length)*addrCost s.width else 0) ∧
      charge s o.log ≤ 2^33*N*(Nat.log 2 N+1)^2 := by
  intro m s o
  obtain ⟨_,size,_,tags,_,_,_,_,_,fit,_⟩ := WriterCharge.make_spec large
  have words : m.rev.reverse.map Prod.snd = flatWords (compile N (plan N)).bank := by
    unfold m; rw [tags,Parser.events_words]
  have logs := (binary_refines large xs _ words fit m.dest.data size).2
  obtain ⟨_,_,bounds⟩ := generated_addresses large xs
  have safe (e : Event) (he : e ∈ o.log) :
      e.addr < (drive s e).limit ∧ (drive s e).limit < 2^s.width ∧
      (drive s e).width < 2^s.width := by
    obtain ⟨hi,hl,hw,_⟩ := bounds e he
    exact ⟨hi,hl,hw⟩
  rw [charge_eq s o.log safe]
  by_cases ok : xs.length = indexBits N (plan N)
  · rw [ite_eq_left ok] at logs ⊢
    refine ⟨fun e he => realize (logs.1 e he) (safe e he).2.1 (safe e he).2.2,?_⟩
    have banks : o.words = s.bank.length := logs.2.1
    have inputs : o.bits = xs.length := logs.2.2
    rw [count,banks,inputs]
    refine ⟨rfl,?_⟩
    have f : s.bank.length ≤ 11*N := by
      have pos : 0 < N := by have := base_size large; omega
      change (m.rev.reverse.map Prod.snd).length ≤ _
      rw [words,(flatCount_spec _).1]
      have := (flatCount_spec (compile N (plan N)).bank).2
      have := (lookup_bound large (l := plan N) (plan_spec large).2.2.2.2.2.1.le).1
      have := (bit_scale large).2.2
      omega
    have g : xs.length ≤ 80*N := ok.le.trans ((fromBinary_spec large xs).2.2.1.trans
      (Nat.mul_le_mul_left _ (bit_scale large).2.2))
    have price : addrCost s.width ≤ 2^26*(Nat.log 2 N+1)^2 :=
      price_bound (Nat.succ_pos _) (fromBinary_spec large xs).2.2.2.1
    refine (Nat.mul_le_mul (show s.bank.length+xs.length ≤ 128*N by omega) price).trans_eq ?_
    ring
  · rw [ite_eq_right ok] at logs ⊢
    have empty : o.log = [] := logs.2
    rw [empty]; simp

/-- Add the observed bit arithmetic, without removing any old charges.
    This does not replace the per-bit countdown inside `Walk`, nor the
    controller's other word operations or its indexed working storage. -/
theorem combined_bound (large : 16 ≤ depth N) (xs : Bits) :
    let m := WriterCharge.make N
    let s := source N xs m.rev.reverse
    let o := SequentialBank.binary large xs (flatBits s.width s.bank)
    (fromBinary large xs).2 + s.width*(Parser.budgetSteps N +
      (m.steps+WriterCharge.continuation large xs m)) + s.width*extra N xs o +
      charge s o.log ≤ 2^45*N^8*(Nat.log 2 N+1)^2 := by
  intro m s o
  obtain ⟨_,_,_,tags,_,_,_,_,_,fit,_⟩ := WriterCharge.make_spec large
  have words : m.rev.reverse.map Prod.snd = flatWords (compile N (plan N)).bank := by
    unfold m; rw [tags,Parser.events_words]
  have old := SequentialBank.combined_bound large xs o (extra_bound large xs _ words fit)
  have cost := (generated_arithmetic large xs).2.2
  have small : 2^33*N*(Nat.log 2 N+1)^2 ≤ 2^44*N^8*(Nat.log 2 N+1)^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.le_self_pow (by decide) _))
  exact (Nat.add_le_add old (cost.trans small)).trans_eq (by ring)

end SequentialArithmetic
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
