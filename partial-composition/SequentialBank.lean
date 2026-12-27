module
public import WriterCharge

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
namespace SequentialBank

open ReverseDecode
variable {N i j k w n p t : ℕ} {l : List ℕ}

/- One read-only bit tape, with the head between the reversed left part and
   the right part. A successful call crosses the requested field to the
   right, then reads its bits high first while returning. The two recursive
   counts describe straight runs; all head motion, including a return
   after EOF, is in the trace. Clocks and transcripts are observations. -/
abbrev Reply := Option ℕ × ℕ

def digit (b : Bool) (x : Option ℕ) := x.map fun y => b.toNat + 2*y

/-- Each recursive edge moves one bit right and its return moves one bit
    left. Skip: count test, EOF test, decrement, both moves. Read: also
    load, double and add. Return to the original head even on a short read.
    The last pair in the judgment is the *returned* head. -/
inductive Walk : ℕ → ℕ → List Bool → List Bool → Reply → List Bool → List Bool → Prop where
  | done {ls rs} : Walk 0 0 ls rs (some 0,1) ls rs
  | short {ls k} : Walk 0 (k+1) ls [] (none,2) ls []
  | eof {ls i w} : Walk (i+1) w ls [] (none,2) ls []
  | readBit {ls rs b k v c l' r' d}
      (next : Walk 0 k (b::ls) rs (v,c) (d::l') r') :
      Walk 0 (k+1) ls (b::rs) (digit d v,c+8) l' (d::r')
  | skip {ls rs b i w v c l' r' d}
      (next : Walk i w (b::ls) rs (v,c) (d::l') r') :
      Walk (i+1) w ls (b::rs) (v,c+5) l' (d::r')

/-- The equations erase the left part of the zipper. `walk` proves that
    this optimization is sound, including its exact cost. -/
def sample : ℕ → List Bool → Reply
  | 0, _ => (some 0,1)
  | _+1, [] => (none,2)
  | k+1, b::bs => let r := sample k bs; (digit b r.1,r.2+8)

def seek (w : ℕ) : ℕ → List Bool → Reply
  | 0, bs => sample w bs
  | _+1, [] => (none,2)
  | i+1, _::bs => let r := seek w i bs; (r.1,r.2+5)

theorem walk (i w : ℕ) (ls rs : List Bool) : Walk i w ls rs (seek w i rs) ls rs := by
  induction i generalizing ls rs with
  | zero =>
    rw [seek]
    induction w generalizing ls rs with
    | zero => exact .done
    | succ k ih =>
      cases rs with
      | nil => exact .short
      | cons b rs => exact .readBit (ih (b::ls) rs)
  | succ i ih =>
    cases rs with
    | nil => exact .eof
    | cons b rs => exact .skip (ih (b::ls) rs)

theorem Walk.unique {ls rs l' r' : List Bool} {x : Reply} (h : Walk i w ls rs x l' r') :
    x = seek w i rs ∧ l' = ls ∧ r' = rs := by
  induction h with
  | done | short | eof => exact ⟨rfl,rfl,rfl⟩
  | readBit _ ih | skip _ ih =>
    obtain ⟨he,hl,rfl⟩ := ih
    cases hl
    rw [seek]
    first | (rw [seek] at he; rw [sample,← he]) | rw [← he]
    exact ⟨rfl,rfl,rfl⟩

private theorem sample_size (k : ℕ) (bs : List Bool) :
    (sample k bs).2 ≤ 8*k+2 ∧ ((sample k bs).1 = none ↔ bs.length < k) := by
  induction k generalizing bs with
  | zero => simp [sample]
  | succ k ih =>
    cases bs with
    | nil => simp [sample]
    | cons b bs =>
      simp only [sample,digit,Option.map_eq_none_iff,List.length_cons,Nat.succ_lt_succ_iff]
      exact ⟨by have := (ih bs).1; omega,(ih bs).2⟩

theorem seek_size (w i : ℕ) (bs : List Bool) :
    (seek w i bs).2 ≤ 5*i+8*w+2 ∧ ((seek w i bs).1 = none ↔ bs.length < i+w) := by
  induction i generalizing bs with
  | zero => simpa only [seek,Nat.mul_zero,Nat.zero_add] using sample_size w bs
  | succ i ih =>
    cases bs with
    | nil => simp [seek]
    | cons b bs =>
      simp only [seek,List.length_cons]
      obtain ⟨bound,miss⟩ := ih bs
      rw [miss]; omega

private theorem through (w : ℕ) (xs ys : List Bool) :
    seek w xs.length (xs ++ ys) = ((sample w ys).1,(sample w ys).2+5*xs.length) := by
  induction xs with
  | nil => simp [seek]
  | cons b xs ih => simp only [List.length_cons,List.cons_append,seek,ih,Nat.mul_succ,Nat.add_assoc]

private theorem sample_cell (w x : ℕ) (rest : List Bool) (fit : x < 2^w) :
    sample w (cellBits w x ++ rest) = (some x,8*w+1) := by
  induction w generalizing x with
  | zero => have : x = 0 := by simpa using fit
            subst x; rfl
  | succ w ih =>
    have bits : cellBits (w+1) x = x.testBit 0 :: cellBits w (x/2) := by
      simp [cellBits,List.ofFn_succ,Nat.testBit_succ]
    have small : x/2 < 2^w := by rw [Nat.div_lt_iff_lt_mul (by decide),← pow_succ]; exact fit
    have bit : (x.testBit 0).toNat = x%2 := by
      rw [Nat.testBit_zero]; by_cases h : x%2 = 1
      · simp [h]
      · simp [show x%2 = 0 by omega]
    rw [bits,List.cons_append,sample,ih _ small]
    simp only [digit,Option.map_some,bit,Nat.mod_add_div,Prod.mk.injEq]
    exact ⟨trivial,by omega⟩

structure Tape where
  width : ℕ
  limit : ℕ
  bits : List Bool

/-- Check the logical word bound before multiplying, then the physical
    end at every bit. The offset uses at most two words when width and
    limit each fit one. No length of a bit list is consulted. -/
def Tape.fetch (a : Tape) (i : ℕ) : Reply :=
  if i < a.limit then let r := seek a.width (i*a.width) a.bits; (r.1,r.2+2)
  else (none,1)

def price (w i : ℕ) := 8*w+1+5*(i*w)+2

/-- For a bad address only the guard fires. For every other request,
    including a partial cell at EOF, the recorded clock is that of a
    run from home back to home plus the guard and offset operation. -/
theorem fetch_trace (a : Tape) (i : ℕ) :
    if i < a.limit then
      ∃ c, a.fetch i = ((a.fetch i).1,c+2) ∧
        Walk (i*a.width) a.width [] a.bits ((a.fetch i).1,c) [] a.bits
    else a.fetch i = (none,1) := by
  split
  next h =>
    rw [Tape.fetch,ite_eq_left h]
    exact ⟨_,rfl,walk _ _ _ _⟩
  next h => rw [Tape.fetch,ite_eq_right h]


theorem fetch_bound (a : Tape) (i : ℕ) :
    (a.fetch i).2 ≤ price a.width a.limit + 1 ∧
    ((a.fetch i).1 = none ↔ a.limit ≤ i ∨ a.bits.length < (i+1)*a.width) := by
  rw [Tape.fetch,price,Nat.succ_mul i]
  split
  next h =>
    obtain ⟨bound,miss⟩ := seek_size a.width (i*a.width) a.bits
    have := Nat.mul_le_mul_right a.width h.le
    dsimp only; rw [miss]; omega
  next h => exact ⟨by omega,iff_of_true rfl (.inl (by omega))⟩

theorem offset_fit (a : Tape) (lim : a.limit < 2^w) (wid : a.width < 2^w)
    (hi : i < a.limit) : (i+1)*a.width < 2^(w+w) := by
  rw [pow_add]; exact Nat.mul_lt_mul_of_lt_of_le (by omega) wid.le (Nat.two_pow_pos _)

def Tape.Hit (a : Tape) (i x : ℕ) (r : Reply) : Prop :=
  i < a.limit ∧ r = (some x,price a.width i) ∧
    Walk (i*a.width) a.width [] a.bits (some x,price a.width i-2) [] a.bits

private theorem hit {a : Tape} {x : ℕ} (hi : i < a.limit)
    (run : seek a.width (i*a.width) a.bits = (some x,8*a.width+1+5*(i*a.width))) :
    a.Hit i x (a.fetch i) := by
  have path := walk (i*a.width) a.width [] a.bits
  rw [run] at path
  exact ⟨hi,by rw [Tape.fetch,ite_eq_left hi,run]; rfl,by rw [price,Nat.add_sub_cancel]; exact path⟩

def packed (w : ℕ) (xs : List ℕ) : Tape := ⟨w,xs.length,flatBits w xs⟩
def single (xs : List Bool) : Tape := ⟨1,xs.length,xs⟩

theorem packed_hit {xs : List ℕ} (fit : ∀ x ∈ xs, x < 2^w) (hi : i < xs.length) :
    (packed w xs).Hit i (atWord xs.toArray i) ((packed w xs).fetch i) := by
  apply hit hi
  have h := through w (flatBits w (xs.take i)) (flatBits w (xs.drop i))
  rw [flatBits_length,List.length_take_of_le hi.le,
    show flatBits w (xs.take i) ++ flatBits w (xs.drop i) = flatBits w xs by
      rw [flatBits,flatBits,← List.flatMap_append,List.take_append_drop]; rfl,
    List.drop_eq_getElem_cons hi,
    show flatBits w (xs[i]::xs.drop (i+1)) = cellBits w xs[i] ++ flatBits w (xs.drop (i+1)) from rfl,
    sample_cell _ _ _ (fit _ (List.getElem_mem hi))] at h
  rw [atWord,List.getElem?_toArray,List.getElem?_eq_getElem hi]
  exact h

theorem single_hit {xs : List Bool} (hi : i < xs.length) :
    (single xs).Hit i (read xs.toArray i).toNat ((single xs).fetch i) := by
  apply hit hi
  have h := through 1 (xs.take i) (xs.drop i)
  rw [List.length_take_of_le hi.le,List.take_append_drop,List.drop_eq_getElem_cons hi] at h
  simp only [single,read,List.getElem?_toArray,List.getElem?_eq_getElem hi,Option.getD_some,
    Nat.mul_one,h,sample,digit,Option.map_some,Nat.mul_zero,Nat.add_zero]

/- The controller receives two physical tapes. It does not receive `Book`,
   the logical contents used to state the refinement. In particular there
   is no bank array, function oracle or direct index lookup in the player. -/
structure Drives where
  bank : Tape
  input : Tape

structure Book where
  width : ℕ
  bank : List ℕ
  input : List Bool

def Book.drives (s : Book) : Drives := ⟨packed s.width s.bank,single s.input⟩
def Book.bit (s : Book) := read s.input.toArray

structure Event where
  isBank : Bool
  addr : ℕ
  reply : Reply

def Event.Valid (s : Book) (e : Event) : Prop :=
  if e.isBank then s.drives.bank.Hit e.addr (atWord s.bank.toArray e.addr) e.reply
  else s.drives.input.Hit e.addr (s.bit e.addr).toNat e.reply

structure Play (α : Type) where
  value : Option α
  log : List Event

instance : Pure Play where
  pure x := ⟨some x,[]⟩

instance : Bind Play where
  bind a f := match a.value with
    | none => ⟨none,a.log⟩
    | some x => let r := f x; ⟨r.value,a.log ++ r.log⟩

def fetch (d : Drives) (isBank : Bool) (i : ℕ) : Play ℕ :=
  let r := (if isBank then d.bank else d.input).fetch i
  ⟨r.1,[⟨isBank,i,r⟩]⟩

variable {α β : Type} {s : Book}

def Play.words (a : Play α) := a.log.countP Event.isBank
def Play.bits (a : Play α) := a.log.countP fun e => !e.isBank
def Play.steps (a : Play α) := (a.log.map fun e => e.reply.2).sum

structure OK (s : Book) (a : Play α) (x : α) (f g : ℕ) : Prop where
  result : a.value = some x
  valid : ∀ e ∈ a.log, e.Valid s
  words : a.words = f
  bits : a.bits = g

theorem ok_pure (s : Book) (x : α) : OK s (pure x) x 0 0 :=
  ⟨rfl,(fun _ h => nomatch h),rfl,rfl⟩

theorem OK.bind {a : Play α} {x : α} {f : α → Play β} {y : β}
    {c d e g : ℕ} (ha : OK s a x c d) (hf : OK s (f x) y e g) :
    OK s (a >>= f) y (c+e) (d+g) := by
  have eq : a >>= f = (⟨(f x).value,a.log ++ (f x).log⟩ : Play β) := by
    change (match a.value with
      | none => Play.mk none a.log
      | some z => Play.mk (f z).value (a.log ++ (f z).log)) = _
    rw [ha.result]
  rw [eq,← ha.words,← hf.words,← ha.bits,← hf.bits]
  refine ⟨hf.result,fun z hz => ?_,List.countP_append,List.countP_append⟩
  exact (List.mem_append.mp hz).elim (ha.valid z) (hf.valid z)

theorem Play.time {a : Play α} (valid : ∀ e ∈ a.log, e.Valid s) :
    a.steps ≤ a.words*price s.width s.bank.length + a.bits*price 1 s.input.length := by
  rw [Play.steps,Play.words,Play.bits]
  generalize a.log = es at valid ⊢
  induction es with
  | nil => simp
  | cons e es ih =>
    have v := valid e (by simp)
    have tail := ih fun z hz => valid z (List.mem_cons_of_mem _ hz)
    simp only [List.map_cons,List.sum_cons,List.countP_cons]
    unfold Event.Valid at v
    cases he : e.isBank <;> simp only [he,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      ↓reduceIte,Nat.add_zero,Nat.succ_mul] at v ⊢
    · obtain ⟨hi,eq,_⟩ := v
      change e.addr < s.input.length at hi
      rw [eq]
      simp only [Book.drives,single,price,Nat.mul_one] at tail ⊢
      omega
    · obtain ⟨hi,eq,_⟩ := v
      change e.addr < s.bank.length at hi
      have := Nat.mul_le_mul_right s.width hi.le
      rw [eq]
      simp only [Book.drives,packed,price] at tail ⊢
      omega

theorem bank_ok (fit : ∀ x ∈ s.bank, x < 2^s.width) (hi : i < s.bank.length) :
    OK s (fetch s.drives true i) (atWord s.bank.toArray i) 1 0 := by
  have hit := packed_hit fit hi
  refine ⟨congrArg Prod.fst hit.2.1,?_,rfl,rfl⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact hit

theorem input_ok (hi : i < s.input.length) :
    OK s (fetch s.drives false i) (s.bit i).toNat 0 1 := by
  have hit := single_hit hi
  refine ⟨congrArg Prod.fst hit.2.1,?_,rfl,rfl⟩
  intro e he
  obtain rfl := List.mem_singleton.mp he
  exact hit

/-- High-to-low input reads, exactly as in `Consumer.load`. -/
def field (d : Drives) (a : ℕ) : ℕ → Play (ℕ × ℕ)
  | 0 => pure (0,0)
  | k+1 => do
    let x ← field d (a+1) k
    let b ← fetch d false a
    return (2*x.1+b,x.2+1)

theorem field_ok (hi : i+k ≤ s.input.length) :
    OK s (field s.drives i k) (Consumer.load s.bit i k) 0 k := by
  induction k generalizing i with
  | zero => exact ok_pure _ _
  | succ k ih =>
    rw [field,Consumer.load]
    refine (ih (i := i+1) (by omega)).bind (e := 0) (g := 1) ?_
    refine (input_ok (s := s) (i := i) (by omega)).bind (e := 0) (g := 0) ?_
    exact ok_pure _ _

/-- Increasing numerical order, stopping at the first failed call.
    The temporary shared/output vectors are still word-model objects. -/
def loop : (n : ℕ) → (Fin n → Play α) → Play (Vector α n)
  | 0, _ => pure ⟨#[],rfl⟩
  | n+1, body => do
    let prev ← loop n (fun i => body i.castSucc)
    let x ← body (Fin.last n)
    return prev.push x

theorem loop_ok {c : ℕ} {body : Fin n → Play α} {out : Fin n → α} {g : Fin n → ℕ}
    (h : ∀ i, OK s (body i) (out i) c (g i)) :
    OK s (loop n body) (Vector.ofFn out) (n*c) (∑ i, g i) := by
  induction n with
  | zero =>
    have v : Vector.ofFn out = (⟨#[],rfl⟩ : Vector α 0) := by
      apply Vector.ext; intro i hi; omega
    rw [v,Nat.zero_mul,Fin.sum_univ_zero]; exact ok_pure _ _
  | succ n ih =>
    have v : Vector.ofFn out =
        (Vector.ofFn fun i : Fin n => out i.castSucc).push (out (Fin.last n)) := by
      apply Vector.ext
      intro i hi
      rw [Vector.getElem_ofFn,Vector.getElem_push]
      split
      · rw [Vector.getElem_ofFn]; rfl
      next h => have : i = n := by omega
                subst i; rfl
    rw [v,loop,Nat.succ_mul,Fin.sum_univ_castSucc]
    refine (ih (body := fun i => body i.castSucc) (out := fun i => out i.castSucc)
      (g := fun i => g i.castSucc) (fun i => h i.castSucc)).bind ?_
    refine (h (Fin.last n)).bind (e := 0) (g := 0) ?_
    exact ok_pure _ _

/-- At the last word start with one parent. The two ordered loops use
    the same requests as `ReverseDecode.parent` and `ReverseDecode.kid`,
    not a precomputed list of responses. -/
def seed (d : Drives) (n : ℕ) : Play Frame := do
  let e := n-1
  let ptr ← fetch d true e
  let x ← fetch d false ptr
  let b := x != 0
  return ⟨e,1,⟨(b,Vector.ofFn fun _ => b.toNat),1,0,1⟩⟩

def shared (T : OrderedFiber.Table N) (d : Drives) (z w : ℕ)
    (prev : Vector ℕ p) (i : Fin p) : Play Consumer.Shared := do
  let r := rowAddr (groups N) z i.val
  let rp ← fetch d true r
  let sp ← fetch d true (r+1)
  let slot ← field d sp w
  let rank ← field d rp (groups N-labels N)
  let q := Consumer.siblings T prev[i.val] rank.1
  return ⟨slot.1,q.1,slot.2+rank.2,q.2⟩

def child (N : ℕ) (d : Drives) (z u : ℕ) (cache : Vector Consumer.Shared p)
    (x : Fin (p*groups N)) : Play (ℕ × ℕ) := do
  let ij := (finProdFinEquiv (m := p) (n := groups N)).symm x
  let r := rowAddr (groups N) z ij.1.val
  let ptr ← fetch d true (r+2+ij.2.val)
  let low ← field d ptr u
  let m := cache[ij.1.val]
  return (Consumer.combine (N := N) u ij.2 m.slot low.1 (m.pattern.testBit ij.2.val),low.2)

def layer (T : OrderedFiber.Table N) (d : Drives) (a : Frame) : Play Frame := do
  let z := header (groups N) a.p a.e
  let u ← fetch d true z
  let w ← fetch d true (z+1)
  let tmp ← loop a.p (shared T d z w a.out.value.2)
  let out ← loop (a.p*groups N) (child N d z u tmp)
  return ⟨z,a.p*groups N,⟨(a.out.value.1,out.map Prod.fst),
    a.out.reads + (∑ i : Fin tmp.size, tmp[i.val].reads) + ∑ j : Fin out.size, out[j.val].2,
    a.out.columns + ∑ i : Fin tmp.size, tmp[i.val].columns,
    a.out.writes + out.size⟩⟩

def play (T : OrderedFiber.Table N) (d : Drives) (links : List ℕ) :=
  links.foldl (fun a _ => a >>= layer T d) (seed d d.bank.limit)

private theorem play_cons (T : OrderedFiber.Table N) (d : Drives) :
    play T d (t::l) = (play T d l >>= layer T d) := by
  let f := fun (a : Play Frame) (_ : ℕ) => a >>= layer T d
  have comm (a : Play Frame) : l.foldl f (a >>= layer T d) = (l.foldl f a >>= layer T d) := by
    induction l generalizing a with
    | nil => rfl
    | cons _ _ ih => exact ih (a >>= layer T d)
  exact comm _

private theorem bank_word (fit : ∀ x ∈ s.bank, x < 2^s.width)
    (hi : i < s.bank.length) {x : ℕ} (hx : atWord s.bank.toArray i = x) :
    OK s (fetch s.drives true i) x 1 0 := hx ▸ bank_ok fit hi

private theorem OK.chain {a : Play α} {x : α} {f : α → Play β} {y : β}
    {c d m n : ℕ} (ha : OK s a x c d) (e g : ℕ) (hm : c+e = m) (hn : d+g = n)
    (hf : OK s (f x) y e g) : OK s (a >>= f) y m n := by
  subst m n; exact ha.bind hf

private theorem shared_ok (T : OrderedFiber.Table N) {z w : ℕ} (prev : Vector ℕ p)
    (i : Fin p) (q : Parent N) (fit : ∀ x ∈ s.bank, x < 2^s.width)
    (safe : q.slot+w ≤ s.input.length ∧ q.rank+(groups N-labels N) ≤ s.input.length)
    (loc : let r := rowAddr (groups N) z i.val
           r+1 < s.bank.length ∧ atWord s.bank.toArray r = q.rank ∧
             atWord s.bank.toArray (r+1) = q.slot) :
    let y := Consumer.prepareRow T s.bit w q prev[i.val]
    OK s (shared T s.drives z w prev i) y 2 y.reads := by
  obtain ⟨hr,rank,slot⟩ := loc
  dsimp only [shared,Consumer.prepareRow]
  have a := bank_word fit (Nat.lt_of_succ_lt hr) rank
  have b := bank_word fit hr slot
  have len : (Consumer.load s.bit q.slot w).2 + (Consumer.load s.bit q.rank
      (groups N-labels N)).2 = w + (groups N-labels N) := by rw [Consumer.load_spec,Consumer.load_spec]
  refine a.chain 1 (w+(groups N-labels N)) rfl (by omega) ?_
  refine b.chain 0 (w+(groups N-labels N)) rfl (Nat.zero_add _) ?_
  refine (field_ok (s := s) safe.1).chain 0 (groups N-labels N) rfl rfl ?_
  refine (field_ok (s := s) safe.2).chain 0 0 rfl rfl ?_
  exact ok_pure _ _

private theorem child_ok {z u : ℕ} (cache : Vector Consumer.Shared p)
    (x : Fin (p*groups N)) (q : Parent N) (fit : ∀ x ∈ s.bank, x < 2^s.width)
    (loc : let ij := (finProdFinEquiv (m := p) (n := groups N)).symm x
           let i := rowAddr (groups N) z ij.1.val+2+ij.2.val
           i < s.bank.length ∧ atWord s.bank.toArray i = q.low[ij.2.val] ∧
             q.low[ij.2.val]+u ≤ s.input.length) :
    let ij := (finProdFinEquiv (m := p) (n := groups N)).symm x
    let y := Consumer.child s.bit u q cache[ij.1.val] ij.2
    OK s (child N s.drives z u cache x) y 1 y.2 := by
  obtain ⟨hi,hptr,safe⟩ := loc
  dsimp only [child,Consumer.child]
  have a := bank_word fit hi hptr
  refine a.chain 0 u rfl (by rw [Consumer.load_spec,Nat.zero_add]) ?_
  refine (field_ok (s := s) safe).bind (e := 0) (g := 0) ?_
  exact ok_pure _ _

/-- An arbitrary prefix of other words may precede the bank. Only the
    right endpoint is supplied. The final frame points to the boundary. -/
theorem play_segment (T : OrderedFiber.Table N) (bank : Bank N l) (pre : List ℕ)
    (shape : s.bank = pre ++ flatWords bank) (safe : InTape s.input.length bank)
    (fit : ∀ x ∈ s.bank, x < 2^s.width) :
    let out := Consumer.consume T s.bit bank
    OK s (play T s.drives l) ⟨pre.length,groups N ^ l.length,out⟩ (flatCount N l) out.reads := by
  induction bank generalizing pre with
  | seed a =>
    have e : s.drives.bank.limit - 1 = pre.length := by
      simp [Book.drives,packed,shape,flatWords]
    have h : atWord s.bank.toArray pre.length = a := by
      rw [shape]; exact (seed_word pre [] a).2.2.2
    have i : pre.length < s.bank.length := by simp [shape,flatWords]
    have j : a < s.input.length := safe
    dsimp only [play,List.foldl_nil,seed,Consumer.consume,flatCount]
    rw [e]
    refine (bank_word fit i h).chain 0 1 rfl rfl ?_
    refine (input_ok (s := s) j).chain 0 0 rfl rfl ?_
    have b : ((s.bit a).toNat != 0) = s.bit a := by cases s.bit a <;> rfl
    rw [b]; exact ok_pure _ _
  | @layer t l u w ps old ih =>
    let p := groups N ^ l.length
    let seg := blockWords u w ps
    let z := header (groups N) p (pre ++ seg).length
    have hs : s.bank = pre ++ (blockWords u w ps ++ flatWords old) := by
      simpa only [flatWords,blockWords,List.cons_append] using shape
    rw [InTape] at safe
    have done := ih (pre ++ seg) (by rw [List.append_assoc]; exact hs) safe.1
    have h := layer_words (u := u) (w := w) pre (flatWords old) ps
    simp only [← hs,List.size_toArray] at h
    obtain ⟨room,cap,hz,hu,hw,rows⟩ := h
    have hp : 0 < p := Nat.pow_pos (Nat.two_pow_pos _)
    obtain ⟨_,hzw,_,_,bounds⟩ := address_bounds hp room
    have zw : z+1 < s.bank.length := hzw.trans_le cap
    let prev := Consumer.consume T s.bit old
    let data := fun i : Fin p => Consumer.prepareRow T s.bit w ps[i.val] prev.value.2[i.val]
    let tmp := Vector.ofFn data
    have a : OK s (loop p (shared T s.drives z w prev.value.2)) tmp (p*2)
        (∑ i : Fin p, tmp[i.val].reads) := by
      simp only [tmp,Vector.getElem_ofFn]
      apply loop_ok
      intro i
      exact shared_ok T _ i ps[i.val] fit ⟨(safe.2 i).1,(safe.2 i).2.1⟩
        ⟨(bounds i.val i.isLt).2.1.trans_le cap,(rows i).1,(rows i).2.1⟩
    let kids := fun x : Fin (p*groups N) =>
      let ij := (finProdFinEquiv (m := p) (n := groups N)).symm x
      Consumer.child s.bit u ps[ij.1.val] tmp[ij.1.val] ij.2
    let out := Vector.ofFn kids
    have b : OK s (loop (p*groups N) (child N s.drives z u tmp)) out (p*groups N*1)
        (∑ i : Fin (p*groups N), out[i.val].2) := by
      simp only [out,Vector.getElem_ofFn]
      apply loop_ok
      intro x
      let ij := (finProdFinEquiv (m := p) (n := groups N)).symm x
      exact child_ok tmp x ps[ij.1.val] fit
        ⟨((bounds _ ij.1.isLt).2.2.2 _ ij.2.isLt).1.trans_le cap,
          (rows ij.1).2.2 ij.2,(safe.2 ij.1).2.2 ij.2⟩
    let A := ∑ i : Fin p, tmp[i.val].reads
    let B := ∑ i : Fin (p*groups N), out[i.val].2
    let C := p*groups N*1
    rw [play_cons]
    refine done.chain (1+(1+(p*2+C))) (A+B) ?_ ?_ ?_
    · unfold C p
      rw [flatCount,Nat.mul_add]; omega
    · exact (Nat.add_assoc prev.reads A B).symm
    dsimp only [layer]
    refine (bank_word fit (Nat.lt_of_succ_lt zw) hu).chain (1+(p*2+C)) (A+B)
      rfl (Nat.zero_add _) ?_
    refine (bank_word fit zw hw).chain (p*2+C) (A+B) rfl (Nat.zero_add _) ?_
    refine a.chain C B rfl rfl ?_
    refine b.chain 0 0 rfl rfl ?_
    change z = pre.length at hz
    change OK s (pure (Frame.mk z _ _)) _ 0 0
    rw [hz]
    exact ok_pure _ _

/-- Refinement against the actual indexed decoder, including all values,
    consumer counts and number of bank probes. No dependency on the indexed
    decoder or the bank records in the implementation of `play`. -/
theorem play_decode (T : OrderedFiber.Table N) (bank : Bank N l)
    (shape : s.bank = flatWords bank) (safe : InTape s.input.length bank)
    (fit : ∀ x ∈ s.bank, x < 2^s.width) :
    let a := s.bank.toArray
    let o := ReverseDecode.decode T s.bit a a.size l
    OK s (play T s.drives l) o.value o.probes o.value.out.reads := by
  have h := (decode_flat T s.bit bank).2
  rw [← shape] at h
  dsimp only
  rw [h]
  exact play_segment T bank [] shape safe fit

/- Handoff. Pack only the parser's values instead of overwriting the
   padded workspace. `left` at the end of emission is the stack of bits
   to the left of the head, most recent first. A write and advance are
   separate, so the additional advances are charged here as well. -/
inductive Emit (w : ℕ) : Packing.PC → List Bool → ℕ → List Bool → Prop where
  | stop {a ls} (h : Packing.step w a = .halt) : Emit w a ls 1 ls
  | more {a b ls n out} (h : Packing.step w a = .more b)
      (next : Emit w b ls n out) : Emit w a ls (n+1) out
  | bit {a b x ls n out} (h : Packing.step w a = .write x b)
      (next : Emit w b (x::ls) n out) : Emit w a ls (n+2) out

theorem emit_of_pack {pc xs} (h : Packing.Trace w pc n xs) (ls : List Bool) :
    Emit w pc ls (n+xs.length) (xs.reverse ++ ls) := by
  induction h generalizing ls with
  | halt e => exact .stop e
  | more e _ ih => rw [Nat.succ_add]; exact .more e (ih ls)
  | @write a b t x out e _ ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show t+1+(out.length+1) = t+out.length+2 by omega]
    exact .bit e (ih (x::ls))

/-- Test for the left marker, move left. The result has empty left side. -/
def rewind : List Bool → List Bool → ℕ → List Bool × ℕ
  | [], rs, t => (rs,t+1)
  | b::ls, rs, t => rewind ls (b::rs) (t+2)

theorem rewind_eq (ls rs : List Bool) (t : ℕ) :
    rewind ls rs t = (ls.reverse ++ rs,t+2*ls.length+1) := by
  induction ls generalizing rs t with
  | nil => simp [rewind]
  | cons b ls ih =>
    rw [rewind,ih,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact Prod.ext rfl (by dsimp; omega)

def handoff (w f : ℕ) := Packing.cost w f + 3*(f*w) + 1

theorem compact (w : ℕ) (words : List ℕ) :
    ∃ left t, Emit w (.read words) [] t left ∧
      rewind left [] t = (flatBits w words,handoff w words.length) := by
  refine ⟨_,_,emit_of_pack (Packing.pack w words) [],?_⟩
  rw [List.append_nil,rewind_eq,List.reverse_reverse,List.append_nil,List.length_reverse,
    flatBits_length,handoff]
  exact Prod.ext rfl (by dsimp; omega)

/-- Copy the MSB-first stream onto a second tape growing to the left.
    Per copied bit: count and EOF tests, read, input advance, decrement,
    move left and write. Two terminal tests, no scan of an excess tail. -/
def copyIndex : ℕ → List Bool → List Bool → ℕ → Option (List Bool) × ℕ
  | 0, [], ys, t => (some ys,t+2)
  | 0, _::_, _, t => (none,t+2)
  | _+1, [], _, t => (none,t+2)
  | n+1, b::xs, ys, t => copyIndex n xs (b::ys) (t+7)

theorem copyIndex_eq (n : ℕ) (xs ys : List Bool) (t : ℕ) :
    copyIndex n xs ys t =
      (if xs.length = n then some (xs.reverse ++ ys) else none,t+7*min n xs.length+2) := by
  induction n generalizing xs ys t with
  | zero => cases xs <;> simp [copyIndex]
  | succ n ih =>
    cases xs with
    | nil => simp [copyIndex]
    | cons b xs =>
      simp only [copyIndex,ih,List.reverse_cons,List.append_assoc,List.singleton_append,
        List.length_cons,Nat.succ.injEq]
      exact Prod.ext rfl (by dsimp; omega)

def finish (d : ℕ) (a : Frame) :=
  let y := Consumer.serialize d a.out.value
  (y.1,y.2.1.toArray)

def Play.project (f : α → β) (a : Play α) : Play β := ⟨a.value.map f,a.log⟩

theorem OK.project {x : α} {a : Play α} {f g : ℕ} (h : OK s a x f g) (fn : α → β) :
    OK s (a.project fn) (fn x) f g :=
  ⟨by rw [Play.project,h.result]; rfl,h.valid,h.words,h.bits⟩

/-- Input is the compact binary tape after `rewind`, *not* a list of
    probes. Neither length is determined by looking at the physical tapes.
    On a wrong-length index the controller issues no requests. -/
def binary (large : 16 ≤ depth N) (xs bits : List Bool) :=
  let p := (synthesize N).value
  let z := (Layout.setup N).value
  match (copyIndex p.tapeBits xs [] 0).1 with
  | none => (⟨none,[]⟩ : Play (Bool × Array (Vector Bool p.header.outBits)))
  | some input =>
    let d : Drives := ⟨⟨z.width,z.words,bits⟩,⟨1,p.tapeBits,input⟩⟩
    let T := Systematic.full (build N).1 (valid large).le
    (play T d p.stages).project (finish p.header.outBits)

def source (N : ℕ) (xs : List Bool) (es : List Parser.Event) : Book :=
  ⟨(synthesize N).value.header.wordBits,es.map Prod.snd,xs.reverse⟩

private theorem source_size {es : List Parser.Event}
    (words : es.map Prod.snd = flatWords (compile N (plan N)).bank) :
    (es.map Prod.snd).length = flatCount N (plan N) := by
  rw [words,(flatCount_spec _).1]

/-- The compact continuation returns the same serialized bits as the
    padded `fromPort`, and issues exactly the decoder's bank and input
    probes in number. The earlier port transfers become `compact`. -/
theorem binary_refines (large : 16 ≤ depth N) (xs : List Bool) (es : List Parser.Event)
    (words : es.map Prod.snd = flatWords (compile N (plan N)).bank)
    (fit : ∀ x ∈ es.map Prod.snd, x < 2^(synthesize N).value.header.wordBits)
    (a : Array ℕ) (allocated : a.size = wordSlots N) :
    let s := source N xs es
    let o := binary large xs (flatBits s.width s.bank)
    o.value = ReverseDecode.binary large xs es a ∧
      if xs.length = indexBits N (plan N) then
        (∀ e ∈ o.log, e.Valid s) ∧ o.words = s.bank.length ∧ o.bits = xs.length
      else o.value = none ∧ o.log = [] := by
  intro s o
  let p := (synthesize N).value
  have size : p.tapeBits = indexBits N (plan N) := by unfold p; rw [synthesize_eq large]
  have stages : p.stages = plan N := by unfold p; rw [synthesize_eq large]
  have len : s.bank.length = flatCount N (plan N) := source_size words
  have copy : (copyIndex p.tapeBits xs [] 0).1 =
      if xs.length = indexBits N (plan N) then some xs.reverse else none := by
    rw [copyIndex_eq,List.append_nil,size]
  have conv : (convert p.tapeBits xs).value =
      if xs.length = indexBits N (plan N) then some xs.reverse.toArray else none := by
    rw [convert_spec,size]
  unfold o binary ReverseDecode.binary
  dsimp only
  unfold p at copy conv
  rw [copy,conv]
  by_cases good : xs.length = indexBits N (plan N)
  · rw [ite_eq_left good,ite_eq_left good,ite_eq_left good]
    let T := Systematic.full (build N).1 (valid large).le
    have safe : InTape s.input.length (compile N (plan N)).bank := by
      change InTape xs.reverse.length _
      rw [List.length_reverse,good]
      exact (Consumer.compiled_safe large).1
    have ok := play_segment (s := s) T (compile N (plan N)).bank [] words safe fit
    let r := fromPort T s.bit Prod.snd es a (Layout.setup N).value.base p.stages
    have port := compiled_port large T s.bit Prod.snd es words a allocated
    obtain ⟨_,_,_,hr,hg,_⟩ := port
    rw [hr] at hg
    have rd : (Consumer.consume T s.bit (compile N (plan N)).bank).reads = xs.length :=
      hg.trans good.symm
    have run := ok.project (finish p.header.outBits)
    have eq : (⟨⟨(Layout.setup N).value.width,(Layout.setup N).value.words,
            flatBits s.width s.bank⟩,⟨1,p.tapeBits,xs.reverse⟩⟩ : Drives) = s.drives := by
      rw [(Layout.setup_spec large).1,size,← good,← len]
      simp only [Book.drives,packed,single,source,s,List.length_reverse]
    unfold p at eq stages
    dsimp only [Option.map]
    rw [eq]
    change (Play.project _ (play T s.drives _)).value = some (finish _ r.value) ∧ _
    have result : finish p.header.outBits r.value =
        finish p.header.outBits ⟨0,groups N ^ (plan N).length,
          Consumer.consume T s.bit (compile N (plan N)).bank⟩ := by
      unfold r p; rw [hr]; rfl
    rw [result,stages]
    exact ⟨run.result,run.valid,run.words.trans len.symm,run.bits.trans rd⟩
  · rw [ite_eq_right good,ite_eq_right good,ite_eq_right good]
    exact ⟨rfl,rfl,rfl⟩

/-- Extra access time, conservatively paying even for a fresh compact
    handoff when the index is malformed. `Play.steps` is just the sum
    of the observed read clocks, not a charge for the remaining controller. -/
def extra (N : ℕ) (xs : List Bool) (o : Play α) :=
  let p := (synthesize N).value
  handoff p.header.wordBits (Layout.setup N).value.words +
    (copyIndex p.tapeBits xs [] 0).2 + o.steps

private theorem budget {f g d : ℕ} (pos : 0 < N) (hd : 0 < d)
    (hf : f ≤ 11*N) (hg : g ≤ 80*N) (hw : w ≤ 4097*d) :
    handoff w f + (7*g+2) + (f*price w f + g*price 1 g) ≤ 2^22*N^2*d := by
  have nd := Nat.le_mul_of_pos_right N hd
  have dn := Nat.le_mul_of_pos_left d pos
  have fw : f*w ≤ 45067*(N*d) :=
    (Nat.mul_le_mul hf hw).trans_eq (by ring)
  have ho : handoff w f ≤ 400000*(N*d) := by
    rw [handoff,Packing.cost,Nat.mul_add,← Nat.mul_assoc f 5,Nat.mul_comm f 5,Nat.mul_assoc 5]
    omega
  have pf : price w f ≤ 300000*(N*d) := by unfold price; omega
  have pg : price 1 g ≤ 411*N := by rw [price,Nat.mul_one]; omega
  have bank : f*price w f ≤ 3300000*(N^2*d) :=
    (Nat.mul_le_mul hf pf).trans_eq (by ring)
  have input : g*price 1 g ≤ 32880*N^2 :=
    (Nat.mul_le_mul hg pg).trans_eq (by ring)
  have := Nat.le_mul_of_pos_right (N^2) hd
  have mul : N*d ≤ N^2*d := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
  rw [Nat.mul_assoc (2^22)]
  omega

theorem extra_bound (large : 16 ≤ depth N) (xs : List Bool) (es : List Parser.Event)
    (words : es.map Prod.snd = flatWords (compile N (plan N)).bank)
    (fit : ∀ x ∈ es.map Prod.snd, x < 2^(synthesize N).value.header.wordBits) :
    let s := source N xs es
    let o := binary large xs (flatBits s.width s.bank)
    extra N xs o ≤ 2^22*N^2*(Nat.log 2 N+1) := by
  intro s o
  let G := indexBits N (plan N)
  let F := flatCount N (plan N)
  let W := (synthesize N).value.header.wordBits
  have pos : 0 < N := by have := base_size large; omega
  have size : (synthesize N).value.tapeBits = G := by rw [synthesize_eq large]
  have len : s.bank.length = F := source_size words
  have f : F ≤ 11*N := by
    have := (flatCount_spec (compile N (plan N)).bank).2
    have := (lookup_bound large (l := plan N) (plan_spec large).2.2.2.2.2.1.le).1
    have := (bit_scale large).2.2
    unfold F; omega
  have g : G ≤ 80*N := (fromBinary_spec large xs).2.2.1.trans
    (Nat.mul_le_mul_left _ (bit_scale large).2.2)
  have w := (fromBinary_spec large xs).2.2.2.1
  have z : (Layout.setup N).value.words = F := by rw [(Layout.setup_spec large).1]
  have charge : o.steps ≤ F*price W F + G*price 1 G := by
    have h := (binary_refines large xs es words fit (WriterCharge.make N).dest.data
      (WriterCharge.make_spec large).2.1).2
    by_cases ok : xs.length = indexBits N (plan N)
    · rw [ite_eq_left ok] at h
      have access := Play.time (s := s) (a := o) h.1
      have banks : o.words = F := h.2.1.trans len
      have inputs : o.bits = G := h.2.2.trans ok
      have ys : s.input.length = G := (List.length_reverse (as := xs)).trans ok
      rw [banks,len,inputs,ys] at access
      exact access
    · rw [ite_eq_right ok] at h
      have empty : o.log = [] := h.2
      rw [Play.steps,empty]
      exact Nat.zero_le _
  dsimp only [extra]
  rw [z,copyIndex_eq,size]
  exact (Nat.add_le_add (Nat.add_le_add_left (show 0+7*min G xs.length+2 ≤ 7*G+2 by omega) _)
    charge).trans (budget pos (Nat.succ_pos _) f g w)

/-- Logical and physical capacities for the generated drives. In
    particular, on acceptance the actual address, one-past index and
    multiplication result in every probe have bounded representations.
    The input length need not fit on rejection: that tape is never read. -/
theorem generated_addresses (large : 16 ≤ depth N) (xs : List Bool) :
    let m := WriterCharge.make N
    let s := source N xs m.rev.reverse
    let o := binary large xs (flatBits s.width s.bank)
    s.bank.length = (Layout.setup N).value.words ∧ s.bank.length < 2^s.width ∧
    ∀ e ∈ o.log, let a := if e.isBank then s.drives.bank else s.drives.input
                 e.addr < a.limit ∧ a.limit < 2^s.width ∧ a.width < 2^s.width ∧
                 (e.addr+1)*a.width < 2^(s.width+s.width) := by
  intro m s o
  obtain ⟨_,size,cap,tags,_,_,_,_,_,fit,_⟩ := WriterCharge.make_spec large
  have words : m.rev.reverse.map Prod.snd = flatWords (compile N (plan N)).bank := by
    unfold m; rw [tags,Parser.events_words]
  have len : s.bank.length = (Layout.setup N).value.words := by
    rw [(Layout.setup_spec large).1]; exact source_size words
  have bank : s.bank.length < 2^s.width := by
    have h := (Layout.setup_spec large).2.2.2.2
    rw [len]
    exact (Nat.le_add_left _ _).trans_lt (h.trans_lt (size ▸ cap))
  refine ⟨len,bank,fun e he => ?_⟩
  have h := (binary_refines large xs _ words fit m.dest.data size).2
  by_cases ok : xs.length = indexBits N (plan N)
  · rw [ite_eq_left ok] at h
    have v := h.1 e he
    have width : s.width = 2*groups N+1 := by
      change (synthesize N).value.header.wordBits = _
      rw [synthesize_eq large]
    have input : s.input.length < 2^s.width := by
      change xs.reverse.length < 2^s.width
      rw [List.length_reverse,ok,width]
      exact ((fromBinary_spec large xs).2.2.1.trans
        (Nat.mul_le_mul_left _ (bit_scale large).2.2)).trans_lt (Consumer.compiled_safe large).2.2
    have one : 1 < 2^s.width := Nat.one_lt_two_pow (by omega)
    unfold Event.Valid at v
    cases hb : e.isBank <;> simp only [hb,Bool.false_eq_true,↓reduceIte] at v ⊢
    · exact ⟨v.1,input,one,offset_fit _ input one v.1⟩
    · have wid : s.width < 2^s.width := Nat.lt_two_pow_self
      exact ⟨v.1,bank,wid,offset_fit _ bank wid v.1⟩
  · rw [ite_eq_right ok] at h
    have empty : o.log = [] := h.2
    rw [empty] at he
    contradiction

/-- Sum with the existing charge, including a *second* payment for the
    old indexed continuation. This prices the new head transitions at
    the same word scale; it does not simulate table or vector accesses. -/
theorem combined_bound (large : 16 ≤ depth N) (xs : List Bool) (o : Play α)
    (h : extra N xs o ≤ 2^22*N^2*(Nat.log 2 N+1)) :
    let w := (synthesize N).value.header.wordBits
    let m := WriterCharge.make N
    (fromBinary large xs).2 + w*(Parser.budgetSteps N +
      (m.steps+WriterCharge.continuation large xs m)) + w*extra N xs o ≤
        2^44*N^8*(Nat.log 2 N+1)^2 := by
  let d := Nat.log 2 N+1
  have pos : 0 < N := by have := base_size large; omega
  have n : N^2 ≤ N^8 := Nat.pow_le_pow_right pos (by decide)
  have bound : extra N xs o ≤ 2^22*N^8*d :=
    h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ n))
  have w := (fromBinary_spec large xs).2.2.2.1
  refine (Nat.add_le_add (WriterCharge.combined_bound large xs) (Nat.mul_le_mul w bound)).trans ?_
  calc
    _ = (2^43+4097*2^22)*N^8*d^2 := by unfold d; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- From N and the binary index, no supplied bank. The original framing
    traces feed a compact tape writer, rewind and two read-only heads.
    Both logs and clocks refer to the same execution used for the result. -/
theorem generated_binary (large : 16 ≤ depth N) (xs tail : List Bool) :
    let p := (synthesize N).value
    let m := WriterCharge.make N
    let a := m.dest.data
    let es := m.rev.reverse
    let s := source N xs es
    let rest := flatBits s.width (List.replicate (a.size-m.dest.next) 0) ++ tail
    ∃ bits left t tape,
      Packing.Trace s.width (.read a.toList) (Packing.cost s.width a.size) bits ∧
      Layout.Run N (bits ++ tail) (Layout.budgetSteps N) (some (s.bank,rest)) ∧
      Parser.Trace s.width p.header.k (.atPC (.init p.stages) s.bank)
        (Parser.cost p.header.k p.stages.length) (some (es,[])) ∧
      Emit s.width (.read s.bank) [] t left ∧
      rewind left [] t = (tape,handoff s.width s.bank.length) ∧
      (let o := binary large xs tape
       o.value = ReverseDecode.binary large xs es a ∧
       o.value = (fromBinary large xs).1.map (fun y => (y.1,y.2.toArray)) ∧
       extra N xs o ≤ 2^22*N^2*(Nat.log 2 N+1) ∧
       (fromBinary large xs).2 + s.width*(Parser.budgetSteps N +
         (m.steps+WriterCharge.continuation large xs m)) + s.width*extra N xs o ≤
           2^44*N^8*(Nat.log 2 N+1)^2 ∧
       if xs.length = indexBits N (plan N) then
         (∀ e ∈ o.log, e.Valid s) ∧ o.words = s.bank.length ∧ o.bits = xs.length
       else o.value = none ∧ o.log = []) := by
  intro p m a es s rest
  obtain ⟨bits,pack,layout,parse,out,_⟩ := WriterCharge.generated_binary large xs tail
  obtain ⟨_,size,_,tags,_,_,_,_,_,fit,_⟩ := WriterCharge.make_spec large
  have words : es.map Prod.snd = flatWords (compile N (plan N)).bank := by
    rw [show es = _ from tags,Parser.events_words]
  obtain ⟨left,t,emit,back⟩ := compact s.width s.bank
  obtain ⟨eq,logs⟩ := binary_refines large xs es words fit a size
  have time := extra_bound large xs es words fit
  exact ⟨bits,left,t,flatBits s.width s.bank,pack,layout,parse,emit,back,eq,
    eq.trans out,time,combined_bound large xs _ time,logs⟩

/-- The directly indexed color and every fixed-width literal, or
    rejection and no probes. The compact binary tape is the one produced
    in `generated_binary`. -/
theorem binary_result (large : 16 ≤ depth N) (xs : List Bool) :
    let m := WriterCharge.make N
    let s := source N xs m.rev.reverse
    let o := binary large xs (flatBits s.width s.bank)
    if h : xs.length = indexBits N (plan N) then
      let t := emitTerm N large (index N xs h)
      ∃ y, o.value = some y ∧ (y.1,y.2.map readBack) = (t.1,t.2.1.toArray) ∧
        y.2.size = groups N ^ (plan N).length ∧
        ∀ j : Fin y.2.size, y.2[j.val].size = Nat.log 2 N+1
    else o.value = none ∧ o.log = [] := by
  intro m s o
  obtain ⟨_,size,_,tags,_,_,_,_,_,fit,_⟩ := WriterCharge.make_spec large
  have words : m.rev.reverse.map Prod.snd = flatWords (compile N (plan N)).bank := by
    unfold m; rw [tags,Parser.events_words]
  obtain ⟨eq,logs⟩ := binary_refines large xs _ words fit m.dest.data size
  have result := WriterCharge.binary_result large xs
  split
  next h =>
    rw [dite_eq_left h] at result
    change o.value = _ at eq
    rw [eq]; exact result
  next h =>
    rw [ite_eq_right h] at logs
    exact logs


end SequentialBank
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
