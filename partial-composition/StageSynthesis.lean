module
public import CachedConsumer

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis

variable {N : ℕ}

/- As in `compile`, operations include transfers, comparisons and loop
   control. `cells` reserves word slots including the output and stack;
   `peak` bounds the unsigned data, not the three accounting observations.
   All inputs except N are computed. No exponentiation or logarithm is a
   primitive, and a division by two below is a right shift. -/
structure Paid (α : Type) where
  value : α
  steps : ℕ
  peak : ℕ
  cells : ℕ

/-- Tail loop: double until the first power at least x. The exponent i is
    also the number of completed iterations. Four setup/exit steps and
    eight per doubling, six slots (x, fuel, i, p and two temporaries).
    Fuel starts at x and only decreases; i ≤ p and p only increases. -/
def climb (x : ℕ) : ℕ → ℕ → ℕ → Paid (ℕ × ℕ)
  | 0, i, p => ⟨(i,p), 4+8*i, max x p, 6⟩
  | f+1, i, p =>
    if x ≤ p then ⟨(i,p), 4+8*i, max x p, 6⟩
    else climb x f (i+1) (p+p)

def ceilPow (x : ℕ) := climb x x 0 1

theorem ceilPow_spec (x : ℕ) : ceilPow x =
    ⟨(Nat.clog 2 x, 2^Nat.clog 2 x), 4+8*Nat.clog 2 x, 2^Nat.clog 2 x, 6⟩ := by
  have cover := Nat.le_pow_clog (by decide : 1 < 2) x
  suffices ∀ f i : ℕ, i ≤ Nat.clog 2 x → Nat.clog 2 x ≤ i+f →
      climb x f i (2^i) =
        ⟨(Nat.clog 2 x, 2^Nat.clog 2 x), 4+8*Nat.clog 2 x, 2^Nat.clog 2 x, 6⟩ from
    this x 0 (Nat.zero_le _) (by rw [zero_add]; exact Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le)
  intro f
  induction f with
  | zero =>
    intro i lo hi
    have eq : i = Nat.clog 2 x := by omega
    rw [eq, climb, max_eq_right cover]
  | succ f ih =>
    intro i lo hi
    rw [climb]
    split
    next stop =>
      have eq := le_antisymm lo (Nat.clog_le_of_le_pow stop)
      rw [eq, max_eq_right cover]
    next more =>
      have lt := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (not_le.mp more)
      rw [← mul_two, ← pow_succ]
      exact ih (i+1) lt (by omega)

/-- Rounding x+1 up before subtracting one handles exact powers as well
    as all intermediate sizes. Both Lean logarithms return zero at zero. -/
theorem floor_eq (x : ℕ) : Nat.clog 2 (x+1) - 1 = Nat.log 2 x := by
  have hi := Nat.clog_le_of_le_pow (show x+1 ≤ 2^(Nat.log 2 x+1) from
    Nat.lt_pow_succ_log_self (by decide) x)
  by_cases h : x = 0
  · simp [h]
  have lo := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    (show 2^Nat.log 2 x < x+1 from Nat.lt_succ_of_le (Nat.pow_log_le_self 2 h))
  omega

structure Header where
  m : ℕ
  a : ℕ
  k : ℕ
  B : ℕ
  n : ℕ
  outBits : ℕ
  wordBits : ℕ

/-- Three squarings, four doubling scans and scalar setup. Retain the
    computed power k, not just its exponent. The four scans share scratch. -/
def readSize (N : ℕ) : Paid Header :=
  let sq := N*N
  let fourth := sq*sq
  let d := ceilPow (N+1)
  let m := ceilPow (fourth*fourth)
  let a := ceilPow (128*m.value.1)
  let b := d.value.1-1
  let n := ceilPow (b+1)
  let w := 2*a.value.2+1
  ⟨⟨m.value.1,a.value.1,a.value.2,b-67,n.value.1-1,b+1,w⟩,
    48+d.steps+m.steps+a.steps+n.steps,
    max 128 (max w (max d.peak (max m.peak (max a.peak n.peak)))), 32⟩

def expected (N : ℕ) : Header :=
  ⟨labels N, bits N, groups N, budget N, depth N, Nat.log 2 N+1, 2*groups N+1⟩

private theorem eighth (N : ℕ) : (N*N*(N*N))*(N*N*(N*N)) = N^8 := by ring

theorem readSize_eq (N : ℕ) : (readSize N).value = expected N := by
  simp only [readSize, eighth, ceilPow_spec, floor_eq, expected, labels, bits, groups,
    budget, depth]

private theorem sizes (large : 16 ≤ depth N) :
    Nat.log 2 N+1 ≤ N ∧ depth N ≤ Nat.log 2 N ∧ groups N ≤ N ∧
      labels N ≤ 8*(Nat.log 2 N+1) := by
  have nz : N ≠ 0 := by have := base_size large; omega
  refine ⟨Nat.log_lt_self 2 nz, Nat.log_le_self _ _,
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1, ?_⟩
  apply Nat.clog_le_of_le_pow
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _

private theorem readSize_cost (large : 16 ≤ depth N) :
    (readSize N).steps ≤ 128*(Nat.log 2 N+1) ∧
    (readSize N).peak ≤ max (80*N) (2^labels N) := by
  obtain ⟨d,n,k,m⟩ := sizes large
  have a := bits_bound N
  have l := Nat.clog_le_of_le_pow (show N+1 ≤ 2^(Nat.log 2 N+1) from
    Nat.lt_pow_succ_log_self (by decide) N)
  have r := Nat.clog_le_of_le_pow (show Nat.log 2 N+1 ≤ 2^(depth N+1) from
    Nat.lt_pow_succ_log_self (by decide) (Nat.log 2 N))
  have dp := Nat.pow_le_pow_right (by decide : 0 < 2) l
  have rp := Nat.pow_le_pow_right (by decide : 0 < 2) r
  rw [pow_succ] at dp rp
  have dl := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have rl : 2^depth N ≤ Nat.log 2 N := Nat.pow_log_le_self 2 (by omega)
  simp only [readSize, eighth, ceilPow_spec, floor_eq]
  change 48+(4+8*Nat.clog 2 (N+1))+(4+8*labels N)+(4+8*bits N)+
    (4+8*Nat.clog 2 (Nat.log 2 N+1)) ≤ _ ∧
    max 128 (max (2*groups N+1) (max (2^Nat.clog 2 (N+1))
      (max (2^labels N) (max (groups N) (2^Nat.clog 2 (Nat.log 2 N+1)))))) ≤ _
  omega

/-- Instrument the trial lengths, charging a comparison even at the
    stopping length. A frame reserves eight words, including the return
    address. The tripled digit is recorded *before* subtracting and halving. -/
def locate (a B : ℕ) : ℕ → ℕ → ℕ → ℕ → Paid ℕ
  | 0, j, t, c => ⟨j,4,max j (max t c),8⟩
  | f+1, j, t, c =>
    if B ≤ c then ⟨j,4,max (f+1) (max j (max t c)),8⟩ else
      let u := (3*t-1)/2
      let next := locate a B f (j+1) u (c+a+u)
      ⟨next.value, next.steps+16, max (f+1) (max (3*t) next.peak), next.cells+8⟩

private theorem locate_spec (a B f j t c : ℕ) (ha : a ≤ N) (hb : B ≤ N)
    (hf : j+f ≤ 4*N) (ht : t ≤ c) (hc : c ≤ 4*N) :
    let r := locate a B f j t c
    r.value = plan.seek a B f j t c ∧ r.value ≤ j+f ∧ r.steps ≤ 4+16*f ∧
      r.peak ≤ 4*N ∧ r.cells ≤ 8+8*f := by
  induction f generalizing j t c with
  | zero =>
    exact ⟨rfl, le_rfl, le_rfl, max_le (by omega) (max_le (ht.trans hc) hc), le_rfl⟩
  | succ f ih =>
    rw [locate, plan.seek]
    split
    · dsimp only; omega
    · obtain ⟨eq,len,cost,peak,space⟩ := ih (j+1) ((3*t-1)/2) (c+a+(3*t-1)/2)
        (by omega) (by omega) (by omega)
      dsimp only
      exact ⟨eq, by omega, by omega, by omega, by omega⟩

/-- After the stop digit, each remaining entry is an actual cons, not a
    constant-time run-length code. Sixteen steps and twelve words per
    level also cover a frame, the list node and the all-fours suffix. -/
def spend : ℕ → ℕ → ℕ → Paid (List ℕ)
  | 0, t, s => ⟨[],4,max t s,4⟩
  | n+1, t, s =>
    let u := (3*t-1)/2
    let peak := max s (max (3*t) (max (n+1) (u+n*4)))
    if s ≤ u+n*4 then
      ⟨(s-n*4) :: List.replicate n 4, 4+16*(n+1), max 4 peak, 4+12*(n+1)⟩
    else
      let next := spend n u (s-u)
      ⟨u :: next.value, next.steps+16, max peak next.peak, next.cells+12⟩

private theorem spend_eq (n t s : ℕ) :
    (spend n t s).value = plan.fillTail n t s ∧ (spend n t s).value.length = n := by
  induction n generalizing t s with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨eq,len⟩ := ih ((3*t-1)/2) (s-(3*t-1)/2)
    simp only [spend, plan.fillTail]
    split <;> simp only [List.length_cons, List.length_replicate, eq, true_and] at *
    exact congrArg Nat.succ len

private theorem spend_cost (n t s : ℕ) (hn : n ≤ 4*N) (ht : t ≤ N) (hs : s ≤ N) :
    let r := spend n t s
    r.steps = 4+16*n ∧ r.peak ≤ 20*N ∧ r.cells = 4+12*n := by
  induction n generalizing t s with
  | zero => exact ⟨rfl, max_le (by omega) (by omega), rfl⟩
  | succ n ih =>
    rw [spend]
    dsimp only
    split
    · dsimp only; omega
    · obtain ⟨cost,peak,cells⟩ := ih ((3*t-1)/2) (s-(3*t-1)/2)
        (by omega) (by omega) (by omega)
      dsimp only; omega

def arrange (p : Header) : Paid (List ℕ) :=
  let count := locate p.a p.B (4*(p.n+1)) 0 4 (p.a+4)
  let base := (count.value+1)*p.a
  let tail := spend count.value 4 (p.B-base-4)
  ⟨4 :: tail.value, 16+count.steps+tail.steps,
    max (p.a+4) (max (count.value+1) (max base (max count.peak tail.peak))),
    8+count.cells+tail.cells⟩

private theorem arrange_spec (large : 16 ≤ depth N) :
    let r := arrange (expected N)
    r.value = plan N ∧ r.steps ≤ 24+128*(depth N+1) ∧
      r.peak ≤ 20*N ∧ r.cells ≤ 20+80*(depth N+1) := by
  obtain ⟨d,n,k,_⟩ := sizes large
  have ha : bits N ≤ N := Nat.lt_two_pow_self.le.trans k
  have hb : budget N ≤ N := by unfold budget; omega
  let c := locate (bits N) (budget N) (4*(depth N+1)) 0 4 (bits N+4)
  obtain ⟨eq,len,cost,peak,cells⟩ := locate_spec (bits N) (budget N) (4*(depth N+1))
    0 4 (bits N+4) ha hb (by omega) (by omega) (by omega)
  let rem := budget N-(c.value+1)*bits N-4
  obtain ⟨tail,tl⟩ := spend_eq c.value 4 rem
  have found : 4 :: (spend c.value 4 rem).value = plan N := by
    rw [tail]; unfold plan rem c; rw [eq]
  have base : (c.value+1)*bits N ≤ budget N := by
    have total := (plan_spec large).2.2.2.2.2.1
    rw [← found, List.length_cons, tl] at total
    omega
  have cl : c.value ≤ 4*(depth N+1) := by simpa only [Nat.zero_add] using len
  obtain ⟨tc,tp,ts⟩ := spend_cost (N:=N) c.value 4 rem (by omega) (by omega)
    (by unfold rem; omega)
  refine ⟨found, ?_⟩
  change 16+c.steps+(spend c.value 4 rem).steps ≤ _ ∧
    max (bits N+4) (max (c.value+1) (max ((c.value+1)*bits N)
      (max c.peak (spend c.value 4 rem).peak))) ≤ _ ∧
    8+c.cells+(spend c.value 4 rem).cells ≤ _
  unfold c at *
  omega

/-- Specialize the sizing pass to the three computed scalars instead of
    asking for `bits N`, `groups N` or `labels N` inside the loop. The
    reversal and all field-width arithmetic have the same charge as `measure`. -/
def sizing (p : Header) (l : List ℕ) : Size :=
  l.reverse.foldl (fun s t =>
    let u := 2*t+23
    let r := s.w + ((p.k-p.m) + u*p.k)
    let seed := s.seed + r*s.p
    let count := s.p*p.k
    let d := s.d+p.a+t
    let w := u+4+d
    ⟨count,d,w,seed,s.steps+24,max s.peak (max seed (max w (max count r)))⟩)
    ⟨1,0,0,0,8,max (max p.a p.k) (max p.m 1)⟩

theorem sizing_eq (N : ℕ) (l : List ℕ) : sizing (expected N) l = measure N l := rfl

structure Inputs where
  header : Header
  stages : List ℕ
  size : Size
  tapeBits : ℕ

/-- Reserve sixteen fixed slots and two more per reversed list node.
    The stage list is last-stage first. The seed cursor is zero-based;
    the required number of tape bits is one larger. -/
def synthesize (N : ℕ) : Paid Inputs :=
  let p := readSize N
  let l := arrange p.value
  let z := sizing p.value l.value
  let width := z.seed+1
  ⟨⟨p.value,l.value,z,width⟩, 16+p.steps+l.steps+z.steps,
    max p.peak (max l.peak (max z.peak width)),
    16+p.cells+l.cells+2*l.value.length⟩

private theorem measured (large : 16 ≤ depth N) :
    ∃ h ≤ 80*N, measure N (plan N) =
      ⟨groups N ^ (plan N).length, budget N, weightBits (bits N) (plan N),
        indexBits N (plan N)-1, 8+(plan N).length*24, h⟩ ∧
      indexBits N (plan N) ≤ 80*N := by
  obtain ⟨d,_,k,_⟩ := sizes large
  have a : bits N ≤ N := Nat.lt_two_pow_self.le.trans k
  have m := (valid large).le
  obtain ⟨_,_,size,_,_,_,_,_,⟨access⟩,_⟩ := linear_degree large
  have cap := (access.indexBits_bounds large size).2.trans
    (Nat.mul_le_mul_left 80 (bit_scale large).2.2)
  have total := (plan_spec large).2.2.2.2.2.1
  obtain ⟨h,hh,eq⟩ := measure_spec total.le (by omega) (by omega) (by omega)
    (by unfold budget; omega) cap
  rw [total] at eq
  exact ⟨h,hh,eq,cap⟩

/-- All constants needed for the directory, layout, consumer and serializer,
    and the exact schedule and sizing pass, from N alone. -/
theorem synthesize_eq (large : 16 ≤ depth N) :
    (synthesize N).value =
      ⟨⟨labels N, bits N, groups N, budget N, depth N, Nat.log 2 N+1, 2*groups N+1⟩,
        plan N, measure N (plan N), indexBits N (plan N)⟩ := by
  obtain ⟨h,_,eq,_⟩ := measured large
  have pos := indexBits_pos N (plan N)
  simp only [synthesize, readSize_eq, (arrange_spec large).1, sizing_eq, eq,
    Nat.sub_add_cancel pos]
  rfl

theorem widths (large : 16 ≤ depth N) :
    let x := (synthesize N).value
    x.size.p = groups N ^ (plan N).length ∧ x.size.d = budget N ∧
    x.size.w = weightBits (bits N) (plan N) ∧ x.size.seed+1 = x.tapeBits ∧
    x.tapeBits ≤ 80*N ∧ x.header.wordBits ≤ 4097*x.header.outBits := by
  obtain ⟨h,_,eq,cap⟩ := measured large
  have pos := indexBits_pos N (plan N)
  have hk := (bit_scale large).2.1
  rw [synthesize_eq large, eq]
  exact ⟨rfl,rfl,rfl,Nat.sub_add_cancel pos,cap,
    show 2*groups N+1 ≤ 4097*(Nat.log 2 N+1) by omega⟩

private theorem cost (large : 16 ≤ depth N) :
    let r := synthesize N
    r.steps ≤ 512*(Nat.log 2 N+1) ∧ r.peak ≤ max (80*N) (2^labels N) ∧
    r.cells ≤ 128*(depth N+1) := by
  obtain ⟨d,n,_,_⟩ := sizes large
  obtain ⟨h,hh,eq,cap⟩ := measured large
  obtain ⟨time,peak⟩ := readSize_cost large
  obtain ⟨stages,t,p,c⟩ := arrange_spec large
  have len := (plan_spec large).2.1
  have pos := indexBits_pos N (plan N)
  have cells : (readSize N).cells = 32 := rfl
  simp only [synthesize, readSize_eq, stages, sizing_eq, eq, cells]
  omega

/-- Word-operation bounds, storage including the retained schedule, and
    a common bit width for data, counters and addresses. -/
theorem synthesize_spec (large : 16 ≤ depth N) :
    let r := synthesize N
    r.value = ⟨expected N, plan N, measure N (plan N), indexBits N (plan N)⟩ ∧
    r.steps ≤ 512*(Nat.log 2 N+1) ∧ r.cells ≤ 128*(depth N+1) ∧
    max r.peak (max r.cells r.steps) < 2^r.value.header.wordBits ∧
    r.cells*r.value.header.wordBits ≤ 128*(depth N+1)*(4097*(Nat.log 2 N+1)) := by
  obtain ⟨time,peak,space⟩ := cost large
  obtain ⟨d,n,_,_⟩ := sizes large
  have wide := (Consumer.compiled_safe large).2.2
  have m := (valid large).le
  have word := (widths large).2.2.2.2.2
  have out : (synthesize N).value.header.outBits = Nat.log 2 N+1 := by
    rw [synthesize_eq large]
  rw [out] at word
  refine ⟨synthesize_eq large, time, space, ?_, Nat.mul_le_mul space word⟩
  have mw := Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show labels N < 2*groups N+1 by omega)
  have count : 512*(Nat.log 2 N+1) < 2^(2*groups N+1) := by
    have half : Nat.log 2 N+1 ≤ 2^Nat.log 2 N := Nat.lt_two_pow_self
    have h := (Nat.pow_log_le_self 2 (show N ≠ 0 by omega)).trans
      ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N))
    have lm := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
    have g := (group_bound large).2.1
    have u := Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show Nat.log 2 N+9 < 2*groups N+1 by omega)
    rw [pow_add] at u
    omega
  rw [synthesize_eq large]
  change _ < 2^(2*groups N+1)
  omega

/-- Add synthesis (including its sizing pass) to the existing fresh
    consumer charge, conservatively allowing `compile` to size again.
    This prices random-access word steps, not a sequential simulation.
    The index is already a finite bit tape; conversion is not charged. -/
theorem charge_bound (large : 16 ≤ depth N) (b : Fin (indexBits N (plan N)) → Bool) :
    (synthesize N).value.header.wordBits * (synthesize N).steps +
      Consumer.charge large b ≤ 2^32*N^8*(Nat.log 2 N+1)^2 := by
  let i := bitIndex N (plan N) b
  have tape_eq : tape N i = b := (bitIndex N (plan N)).injective (tape_spec N i)
  obtain ⟨_,_,words,_,io,bits⟩ := Consumer.fresh_spec large i
  rw [tape_eq] at words io bits
  obtain ⟨_,k,w⟩ := bit_scale large
  let d := Nat.log 2 N+1
  have wide : 2*groups N+1 ≤ 4097*d := by unfold d; omega
  have hd : 1 ≤ d := Nat.succ_pos _
  have hn : 1 ≤ N := by have := base_size large; omega
  have nd := Nat.le_mul_of_pos_right N hd
  have dn := Nat.le_mul_of_pos_left d hn
  have wd := Nat.mul_le_mul_right d w
  have time := (cost large).1
  have steps : (synthesize N).steps + ((Consumer.fresh large b).2.2.1 +
      8*(Consumer.fresh large b).2.2.2.2) ≤ 1712*(N*d) := by
    rw [io]
    unfold d at *
    omega
  have cap : 1712*(N*d) ≤ 1712*(N^8*d) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) N))
  rw [synthesize_eq large]
  unfold Consumer.charge
  rw [Nat.add_left_comm, ← Nat.mul_add]
  refine (Nat.add_le_add bits (Nat.mul_le_mul wide (steps.trans cap))).trans ?_
  change 2^31*N^8*d^2 + 4097*d*(1712*(N^8*d)) ≤ 2^32*N^8*d^2
  calc
    _ = (2^31+4097*1712)*N^8*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Feed the synthesized schedule and seed directly to the construction
    pass. As in `Consumer.fresh`, `build`, `run` and `consume` refer to
    the size constants by their N-indexed names; `synthesize_eq` justifies
    supplying those from the header. No second sizing pass is needed. -/
def fromSize (large : 16 ≤ depth N) (b : ℕ → Bool) :=
  let r := synthesize N
  let p := r.value
  let dir := build N
  let s := run N p.size.seed p.stages
  let o := Consumer.consume (Systematic.full dir.1 (valid large).le) b s.bank
  let out := Consumer.serialize p.header.outBits o.value
  (out.1, out.2.1, dir.2 + out.2.2 + p.header.wordBits*(r.steps+s.steps+o.steps+8*out.2.2))

/-- `readBack` observes the serialized output, not an extra machine pass.
    Compare arrays to forget only the dependent length indices. -/
theorem fromSize_spec (large : 16 ≤ depth N) (i : Fin (termCount N (plan N))) :
    let o := fromSize large (LocalRead.extend (tape N i))
    (o.1, (o.2.1.map readBack).toArray) =
      ((emitTerm N large i).1, (emitTerm N large i).2.1.toArray) ∧
    o.2.2 ≤ 2^32*N^8*(Nat.log 2 N+1)^2 := by
  have ref := (Consumer.fresh_spec large i).2.1
  have h := congrArg (fun x => (x.1,x.2.toArray)) ref
  have bound := charge_bound large (tape N i)
  dsimp only [fromSize]
  rw [synthesize_eq large]
  dsimp only [Consumer.fresh, compile] at h
  refine ⟨h, le_trans ?_ bound⟩
  simp only [synthesize_eq large, Consumer.charge, Consumer.fresh, compile]
  rw [Nat.add_left_comm ((2*groups N+1)*(synthesize N).steps), ← Nat.mul_add]
  exact Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ (by omega))

end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis
