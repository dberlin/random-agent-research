module
public import SequentialArithmetic

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
namespace SequentialArithmetic.SequentialCountdown

open SequentialBank
variable {n i k t N w : ℕ} {ls rs left right lo hi marks : Bits} {out : Option Bits}

/- First subtract the two endpoints, keeping the lower endpoint. Then
   decrement by starting a subtraction against a blank track with borrow
   set. A final borrow detects zero, *before* testing the data tape for
   EOF. A successful decrement moves right and writes a one-bit return
   marker: false for a skip, true for a sample. The reverse pass restores
   the head and prepends one output bit per sample, unless EOF aborted it.
   `back` with an empty marker track is terminal. -/
inductive Phase where
  | span
  | skip (width : Bits)
  | read

inductive State where
  | prepare (rs : Bits) (pc : AddrPC)
  | sweep (phase : Phase) (marks ls rs : Bits) (pc : PC)
  | back (marks ls rs : Bits) (out : Option Bits)

def State.live : State → Prop
  | .back [] .. => False
  | _ => True

def start (lo hi ls rs : Bits) : State :=
  .sweep .span [] ls rs (.go false hi lo [])

def count (p : Phase) (marks ls rs xs : Bits) : State :=
  .sweep p marks ls rs (.go true xs [] [])

def advance (p : Phase) (take : Bool) (marks ls rs xs : Bits) : State :=
  match rs with
  | [] => .back marks ls [] none
  | b::bs => count p (take::marks) (b::ls) bs xs

def branch (p : Phase) (marks ls rs : Bits) (borrow : Bool) (ys zs : Bits) : State :=
  match p with
  | .span => if borrow then .back marks ls rs none else count (.skip zs) marks ls rs ys
  | .skip len => if borrow then count .read marks ls rs len else advance p false marks ls rs zs
  | .read => if borrow then .back marks ls rs (some []) else advance p true marks ls rs zs

def tick : State → State
  | .prepare r (.done none) => .back [] [] r none
  | .prepare r (.done (some (lo,hi))) => start lo hi [] r
  | .prepare r pc => .prepare r (addrStep pc)
  | .sweep p ms l r (.halt b _ ys zs) => branch p ms l r b ys zs
  | .sweep p ms l r pc => .sweep p ms l r (step .sub pc)
  | .back (take::ms) (b::l) r x => .back ms l (b::r) (if take then x.map (b::·) else x)
  | s => s

/-- One full round trip of the counter heads and a branch, including
    any outward data-head movement. -/
def trip (n : ℕ) := 2*n+3

private theorem sweep_run (p : Phase) (ms l r : Bits) (b : Bool) (xs ys : Bits) :
    let z := scan .sub b xs ys
    Path tick State.live (.sweep p ms l r (.go b xs ys [])) (trip xs.length)
      (branch p ms l r z.flag ys z.out) := by
  have h : Path tick State.live _ _ _ :=
    (scan_run .sub b xs ys).lift (.sweep p ms l r) (by
      intro s live; cases s <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [(scan_size _ _ _ _).2] at h
  exact h.last trivial

private theorem dec (n i : ℕ) (fit : i < 2^n) :
    let d := scan .sub true (cellBits n i) []
    d.flag = decide (i = 0) ∧ (i ≠ 0 → d.out = cellBits n (i-1)) := by
  let d := scan .sub true (cellBits n i) []
  have sz : d.out.length = n := (scan_size _ _ _ _).1.trans (by simp [cellBits])
  have small := value_lt d.out
  rw [sz] at small
  have sub := sub_exact true (cellBits n i) [] (Nat.zero_le _)
  change value d.out + 0 + 1 = value (cellBits n i) + 2^(cellBits n i).length*d.flag.toNat at sub
  rw [value_cell fit,show (cellBits n i).length = n by simp [cellBits]] at sub
  change d.flag = _ ∧ (_ → d.out = _)
  cases h : d.flag <;> rw [h] at sub <;> simp only [Bool.toNat_false,Bool.toNat_true,
    Nat.mul_zero,Nat.mul_one] at sub
  · have pos : i ≠ 0 := by omega
    refine ⟨by simp [pos],fun _ => ?_⟩
    have eq := cell_value d.out
    rw [sz,show value d.out = i-1 by omega] at eq
    exact eq.symm
  · have zero : i = 0 := by omega
    simp [zero]

private theorem zero_run (n : ℕ) (p : Phase) (ms l r : Bits) :
    Path tick State.live (count p ms l r (cellBits n 0)) (trip n)
      (branch p ms l r true [] (scan .sub true (cellBits n 0) []).out) := by
  have h := sweep_run p ms l r true (cellBits n 0) []
  dsimp only at h
  rw [show (cellBits n 0).length = n by simp [cellBits],(dec n 0 (Nat.two_pow_pos _)).1] at h
  exact h

private theorem succ_run (fit : i+1 < 2^n) (p : Phase) (ms l r : Bits) :
    Path tick State.live (count p ms l r (cellBits n (i+1))) (trip n)
      (branch p ms l r false [] (cellBits n i)) := by
  have h := sweep_run p ms l r true (cellBits n (i+1)) []
  obtain ⟨flag,diff⟩ := dec n (i+1) fit
  dsimp only at h
  rw [show (cellBits n (i+1)).length = n by simp [cellBits],flag,diff (by omega)] at h
  exact h

/-- The clocks below are observations. Each crossed bit pays one trip
    and one return move; there is one final trip in each phase entered. -/
def readTime (n k len : ℕ) := trip n + min k len * (trip n+1)

def moveTime (n i k len : ℕ) :=
  trip n + (if i ≤ len then trip n else 0) + min (i+k) len * (trip n+1)

def walkTime (n i k len : ℕ) := trip n + moveTime n i k len

private def Runs (n i k : ℕ) (ms l r l' r' : Bits) (x : Option Bits) : Prop :=
  Path tick State.live (count (.skip (cellBits n k)) ms l r (cellBits n i))
    (moveTime n i k r.length) (.back ms l' r' x) ∧
  (i = 0 → Path tick State.live (count .read ms l r (cellBits n k))
    (readTime n k r.length) (.back ms l' r' x))

private theorem runs_zero (h : Path tick State.live (count .read marks ls rs (cellBits n k))
    (readTime n k rs.length) (.back marks left right out)) :
    Runs n 0 k marks ls rs left right out := by
  refine ⟨?_,fun _ => h⟩
  rw [moveTime,ite_eq_left (Nat.zero_le _),Nat.zero_add,Nat.add_assoc]
  exact (zero_run n (.skip (cellBits n k)) marks ls rs).trans h

/-- Refine the existing walk derivation, not a second recursive seek.
    Pending return markers allow the induction to stop mid-rewind. -/
private theorem simulate {r : Reply} (h : Walk i k ls rs r left right)
    (fi : i < 2^n) (fk : k < 2^n) (ms : Bits) :
    ∃ x : Option Bits, x.map value = r.1 ∧ (∀ bs ∈ x, bs.length = k) ∧
      Runs n i k ms ls rs left right x := by
  induction h generalizing ms with
  | @done l r =>
    refine ⟨some [],rfl,by simp,runs_zero ?_⟩
    rw [readTime,min_eq_left (Nat.zero_le _),Nat.zero_mul,Nat.add_zero]
    exact zero_run n .read ms l r
  | @short l k =>
    refine ⟨none,rfl,by simp,runs_zero ?_⟩
    simp only [readTime,List.length_nil,Nat.min_zero,Nat.zero_mul,Nat.add_zero]
    exact succ_run fk .read ms l []
  | @eof l i k =>
    refine ⟨none,rfl,by simp,?_,by simp⟩
    rw [moveTime,List.length_nil,ite_eq_right (by omega),Nat.min_zero,Nat.zero_mul,
      Nat.add_zero,Nat.add_zero]
    exact succ_run fi (.skip (cellBits n k)) ms l []
  | @readBit l r b k v c l' r' d _ ih =>
    obtain ⟨x,val,len,_,run⟩ := ih fi (by omega) (true::ms)
    refine ⟨x.map (d::·),?_,?_,runs_zero ?_⟩
    · change _ = digit d v
      change x.map value = v at val
      rw [← val]; cases x <;> rfl
    · cases x with
      | none => simp
      | some bs => simp [len bs rfl]
    · have path := (succ_run fk .read ms l (b::r)).trans (run rfl)
      rw [readTime,List.length_cons,show min (k+1) (r.length+1) = min k r.length+1 by omega,
        Nat.succ_mul,
        show trip n + (min k r.length * (trip n+1) + (trip n+1)) =
          trip n + readTime n k r.length + 1 by unfold readTime; omega]
      exact path.last trivial
  | @skip l r b i k v c l' r' d _ ih =>
    obtain ⟨x,val,len,run,_⟩ := ih (by omega) fk (false::ms)
    refine ⟨x,val,len,?_,by simp⟩
    have path := (succ_run fi (.skip (cellBits n k)) ms l (b::r)).trans run
    rw [moveTime,List.length_cons,
      show (if i+1 ≤ r.length+1 then trip n else 0) =
        (if i ≤ r.length then trip n else 0) by split_ifs <;> omega,
      show min (i+1+k) (r.length+1) = min (i+k) r.length+1 by omega,
      Nat.succ_mul,show trip n + (if i ≤ r.length then trip n else 0) +
        (min (i+k) r.length * (trip n+1) + (trip n+1)) =
          trip n + moveTime n i k r.length + 1 by unfold moveTime; omega]
    exact path.last trivial

/-- A bank walk is implemented with exactly the observed clock and a
    fixed-width bit string, including leading zeros, or no string at EOF. -/
theorem walk_run {r : Reply} (h : Walk i k ls rs r left right) (fit : i+k < 2^n) :
    Path tick State.live (start (cellBits n i) (cellBits n (i+k)) ls rs)
      (walkTime n i k rs.length) (.back [] left right (r.1.map (cellBits k))) := by
  have span := sweep_run .span [] ls rs false (cellBits n (i+k)) (cellBits n i)
  dsimp only at span
  rw [subtract fit (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
    show (cellBits n (i+k)).length = n by simp [cellBits]] at span
  obtain ⟨x,val,len,run,_⟩ := simulate (n := n) h (by omega) (by omega) []
  have enc : r.1.map (cellBits k) = x := by
    rw [← val]
    cases x with
    | none => rfl
    | some xs =>
      have size := len xs rfl
      rw [← size]
      exact congrArg some (cell_value xs)
  rw [enc]
  exact span.trans run

/-- Every complete run, and conversely every bank walk, for arbitrary
    equal-width ordered endpoints. No assumption on the tape length. -/
theorem walk_iff (size : hi.length = lo.length) (ordered : value lo ≤ value hi) :
    Path tick State.live (start lo hi ls rs) t (.back [] left right out) ↔
      t = walkTime lo.length (value lo) (value hi-value lo) rs.length ∧
      ∃ r, Walk (value lo) (value hi-value lo) ls rs r left right ∧
        out = r.1.map (cellBits (value hi-value lo)) := by
  have run {r : Reply} {l' r' : Bits}
      (h : Walk (value lo) (value hi-value lo) ls rs r l' r') :
      Path tick State.live (start lo hi ls rs)
        (walkTime lo.length (value lo) (value hi-value lo) rs.length)
        (.back [] l' r' (r.1.map (cellBits (value hi-value lo)))) := by
    have p := walk_run (n := lo.length) h (by
      rw [Nat.add_sub_of_le ordered,← size]; exact value_lt _)
    have eq := cell_value hi
    rw [size] at eq
    rw [Nat.add_sub_of_le ordered,cell_value,eq] at p
    exact p
  constructor
  · intro p
    have h := walk (value lo) (value hi-value lo) ls rs
    obtain ⟨time,eq⟩ := p.unique (run h) (fun z => z) (fun z => z)
    cases eq
    exact ⟨time,_,h,rfl⟩
  · rintro ⟨rfl,r,h,rfl⟩
    exact run h

theorem walk_bound (n i k len : ℕ) :
    1 + walkTime n i k len ≤ (min (i+k) len + 3) * (2*n+4) := by
  rw [walkTime,moveTime,Nat.add_mul,trip,show 2*n+3+1 = 2*n+4 by omega]
  split <;> omega

def fetchTime (w : ℕ) (a : Tape) (i : ℕ) :=
  if i < a.limit then addrCost w + 1 + walkTime (w+w) (i*a.width) a.width a.bits.length
  else 2*w+4

private theorem prepare_run {u : Option (Bits × Bits)} {a : Tape}
    (p : Path addrStep AddrPC.live (entry w a i) t (.done u)) :
    Path tick State.live (.prepare a.bits (entry w a i)) (t+1)
      (tick (.prepare a.bits (.done u))) := by
  have run : Path tick State.live _ _ _ :=
    p.lift (.prepare a.bits) (by
      intro s live; cases s <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  exact run.last trivial

/-- One path from the three encoded word registers, with a physical
    tape, through the address machine, interval subtraction and countdown.
    Logical rejection does not enter the countdown. -/
theorem fetch_run (a : Tape) (fi : i < 2^w) (fl : a.limit < 2^w) (fw : a.width < 2^w) :
    Path tick State.live (.prepare a.bits (entry w a i)) (fetchTime w a i)
      (.back [] [] a.bits ((a.fetch i).1.map (cellBits a.width))) := by
  rw [fetchTime,Tape.fetch]
  split
  next ok =>
    have prep := prepare_run ((address_iff a fi fl fw (addrCost w)
      (some (interval w a i))).mpr (by rw [ite_eq_left ok]))
    have fit := offset_fit a fl fw ok
    rw [Nat.succ_mul] at fit
    have run := walk_run (walk (i*a.width) a.width [] a.bits) fit
    rw [← Nat.succ_mul] at run
    exact prep.trans run
  next bad =>
    exact prepare_run ((address_iff a fi fl fw (2*w+3) none).mpr (by rw [ite_eq_right bad]))

theorem fetch_iff (a : Tape) (fi : i < 2^w) (fl : a.limit < 2^w) (fw : a.width < 2^w) :
    Path tick State.live (.prepare a.bits (entry w a i)) t (.back [] left right out) ↔
      t = fetchTime w a i ∧ left = [] ∧ right = a.bits ∧
        out = (a.fetch i).1.map (cellBits a.width) := by
  constructor
  · intro p
    obtain ⟨time,eq⟩ := p.unique (fetch_run a fi fl fw) (fun z => z) (fun z => z)
    cases eq
    exact ⟨time,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact fetch_run a fi fl fw

theorem fetch_none (a : Tape) (fi : i < 2^w) (fl : a.limit < 2^w) (fw : a.width < 2^w) :
    Path tick State.live (.prepare a.bits (entry w a i)) t (.back [] [] a.bits none) ↔
      t = fetchTime w a i ∧ (a.limit ≤ i ∨ a.bits.length < (i+1)*a.width) := by
  rw [fetch_iff a fi fl fw]
  simp only [eq_comm (a := (none : Option Bits)),Option.map_eq_none_iff,(fetch_bound a i).2,
    true_and]

/-- The number of data bits crossed is already charged by the old
    clock; use this without presuming a successful read. -/
private theorem crossed {r : Reply} (h : Walk i k ls rs r left right) :
    min (i+k) rs.length + 1 ≤ r.2 := by
  induction h with
  | done | short | eof => simp
  | readBit _ ih | skip _ ih =>
    simp only [List.length_cons] at ih ⊢
    omega

/-- Total of the new clocks, *including* the address stage. -/
def fetchCharge (s : Book) (es : List Event) :=
  (es.map fun e => fetchTime s.width (drive s e) e.addr).sum

private theorem event_run {s : Book} {e : Event} (real : Realized s e)
    (ok : e.addr < (drive s e).limit) (fl : (drive s e).limit < 2^s.width)
    (fw : (drive s e).width < 2^s.width) :
    let a := drive s e
    Path tick State.live (.prepare a.bits (entry s.width a e.addr))
      (fetchTime s.width a e.addr) (.back [] [] a.bits (e.reply.1.map (cellBits a.width))) ∧
    fetchTime s.width a e.addr ≤ addrCost s.width + e.reply.2*(4*s.width+4) := by
  intro a
  obtain ⟨_,low,high,h⟩ := real
  rw [low,high,Nat.succ_mul,Nat.add_sub_cancel_left] at h
  have eq : e.reply.1 = (a.fetch e.addr).1 := by
    rw [Tape.fetch,ite_eq_left ok]
    have val := congrArg Prod.fst h.unique.1
    exact val
  refine ⟨by rw [eq]; exact fetch_run a (ok.trans fl) fl fw,?_⟩
  rw [fetchTime,ite_eq_left ok,Nat.add_assoc]
  apply Nat.add_le_add_left
  refine (walk_bound _ _ _ _).trans ?_
  have paid : min (e.addr*a.width+a.width) a.bits.length + 3 ≤ e.reply.2 := by
    have b := crossed h
    change min (e.addr*a.width+a.width) a.bits.length + 1 ≤ e.reply.2-2 at b
    omega
  exact Nat.mul_le_mul paid (by omega)

private theorem total {s : Book} {es : List Event}
    (h : ∀ e ∈ es, let a := drive s e
      e.addr < a.limit ∧ a.limit < 2^s.width ∧ a.width < 2^s.width ∧
      fetchTime s.width a e.addr ≤ addrCost s.width + e.reply.2*(4*s.width+4)) :
    fetchCharge s es ≤ charge s es + (es.map fun e => e.reply.2).sum*(4*s.width+4) := by
  induction es with
  | nil => simp [fetchCharge,charge]
  | cons e es ih =>
    obtain ⟨ok,fl,fw,b⟩ := h e (by simp)
    have rest := ih fun z hz => h z (List.mem_cons_of_mem _ hz)
    unfold fetchCharge charge at rest ⊢
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,
      Nat.add_mul]
    dsimp only
    rw [address_spec (drive s e) (ok.trans fl) fl fw,ite_eq_left ok]
    exact (Nat.add_le_add b rest).trans_eq (by dsimp only; omega)

private theorem old_extra (large : 16 ≤ depth N) (xs : Bits) :
    let m := WriterCharge.make N
    let s := source N xs m.rev.reverse
    let o := SequentialBank.binary large xs (flatBits s.width s.bank)
    extra N xs o ≤ 2^22*N^2*(Nat.log 2 N+1) := by
  intro m s o
  obtain ⟨_,_,_,tags,_,_,_,_,_,fit,_⟩ := WriterCharge.make_spec large
  have words : m.rev.reverse.map Prod.snd = flatWords (compile N (plan N)).bank := by
    unfold m; rw [tags,Parser.events_words]
  exact extra_bound large xs _ words fit

/-- Every request of the generated controller, including input-bit
    requests, has a home-to-home bit path with exactly this output.
    The sum includes arithmetic, transfer and all counter/head work.
    On a malformed index the log is empty, without a length assumption. -/
theorem generated_countdown (large : 16 ≤ depth N) (xs : Bits) :
    let m := WriterCharge.make N
    let s := source N xs m.rev.reverse
    let o := SequentialBank.binary large xs (flatBits s.width s.bank)
    (∀ e ∈ o.log, let a := drive s e
      Path tick State.live (.prepare a.bits (entry s.width a e.addr))
        (fetchTime s.width a e.addr) (.back [] [] a.bits (e.reply.1.map (cellBits a.width)))) ∧
      fetchCharge s o.log ≤ 2^38*N^2*(Nat.log 2 N+1)^2 := by
  intro m s o
  obtain ⟨real,_,cost⟩ := generated_arithmetic large xs
  obtain ⟨_,_,safe⟩ := generated_addresses large xs
  refine ⟨fun e he => ?_,?_⟩
  · obtain ⟨ok,fl,fw,_⟩ := safe e he
    exact (event_run (real e he) ok fl fw).1
  have bound : fetchCharge s o.log ≤ charge s o.log + o.steps*(4*s.width+4) := by
    apply total
    intro e he
    obtain ⟨ok,fl,fw,_⟩ := safe e he
    exact ⟨ok,fl,fw,(event_run (real e he) ok fl fw).2⟩
  let d := Nat.log 2 N+1
  have old : o.steps ≤ 2^22*N^2*d := (Nat.le_add_left _ _).trans (old_extra large xs)
  have width : s.width ≤ 4097*d := (fromBinary_spec large xs).2.2.2.1
  have rate : 4*s.width+4 ≤ 2^15*d := by unfold d at *; omega
  have arith : charge s o.log ≤ 2^33*N^2*d^2 :=
    cost.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
  refine (bound.trans (Nat.add_le_add arith (Nat.mul_le_mul old rate))).trans ?_
  change _ ≤ 2^38*N^2*d^2
  calc
    _ = (2^33+2^37)*N^2*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Conservatively retain the old bank and controller charges and pay
    the entire new per-request path in addition. This does not implement
    the controller's separate indexed work store or register loading. -/
theorem combined_bound (large : 16 ≤ depth N) (xs : Bits) :
    let m := WriterCharge.make N
    let s := source N xs m.rev.reverse
    let o := SequentialBank.binary large xs (flatBits s.width s.bank)
    (fromBinary large xs).2 + s.width*(Parser.budgetSteps N +
      (m.steps+WriterCharge.continuation large xs m)) + s.width*extra N xs o +
      fetchCharge s o.log ≤ 2^45*N^8*(Nat.log 2 N+1)^2 := by
  intro m s o
  have old := SequentialBank.combined_bound large xs o (old_extra large xs)
  have pos : 0 < N := by have := base_size large; omega
  have small : 2^38*N^2*(Nat.log 2 N+1)^2 ≤ 2^44*N^8*(Nat.log 2 N+1)^2 :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right pos (by decide)))
  exact (Nat.add_le_add old ((generated_countdown large xs).2.trans small)).trans_eq (by ring)

end SequentialArithmetic.SequentialCountdown
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
