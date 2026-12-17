module
public import Uniform
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

/-! Clocked oracle verifiers, on all binary inputs. An index q addresses the
q-th string in length-lex order; every query is below 2^clock - 1. -/
namespace Oracle.PH
open Word

abbrev Input := List Bool
abbrev Language := Set Input

def unary (j : ℕ) : Input := List.replicate (tally j) true
def support : Language := Set.range unary

theorem unary_inj : Function.Injective unary := by
  intro a b h
  apply tally_strict.injective
  simpa [unary] using congrArg List.length h

/-- The power is computed before saturation only on a base ≤ n+1 and
an exponent ≤ n+3; in particular it never has t_j bits for a late j. -/
def capped (n : ℕ) : ℕ → ℕ
  | 0 => min 16 (n+1)
  | j+1 => min (capped n j ^ (j+3)) (n+1)

theorem capped_eq (n j : ℕ) : capped n j = min (tally j) (n+1) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [capped, ih, tally_step]
    rcases le_total (tally j) (n+1) with h | h
    · rw [min_eq_left h]
    · have h₁ := Nat.le_self_pow (by omega : j+3 ≠ 0) (n+1)
      have h₂ := Nat.pow_le_pow_left h (j+3)
      rw [min_eq_right h, min_eq_right h₁, min_eq_right (h₁.trans h₂)]

/-- Serial, bounded fan-in. A true polarity means OR. -/
def gate (pol : Bool) (f : ℕ → Bool) : ℕ → Bool
  | 0 => !pol
  | n+1 => if pol then gate pol f n || f n else gate pol f n && f n

theorem gate_or (f : ℕ → Bool) (n : ℕ) : gate true f n = true ↔ ∃ r < n, f r = true := by
  induction n with
  | zero => simp [gate]
  | succ n ih =>
    simp only [gate, ite_true, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨r,h,hf⟩ | hf)
      · exact ⟨r,by omega,hf⟩
      · exact ⟨n,by omega,hf⟩
    · rintro ⟨r,h,hf⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl | h'
      · exact Or.inr hf
      · exact Or.inl ⟨r,h',hf⟩

theorem gate_dual (pol : Bool) (f : ℕ → Bool) (n : ℕ) :
    gate (!pol) (fun i => !(f i)) n = !(gate pol f n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [gate, gate, ih]; cases pol <;> simp

theorem gate_const (pol b : Bool) (n : ℕ) (hn : 0 < n) : gate pol (fun _ => b) n = b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; cases pol <;> simp [gate]
    · rw [gate, ih (by omega)]; cases pol <;> simp

def acceptsSupport (x : Input) : Bool :=
  x.all id && gate true (fun j => decide (capped x.length j = x.length)) (x.length+1)

theorem support_spec (x : Input) : acceptsSupport x = true ↔ x ∈ support := by
  simp only [acceptsSupport, Bool.and_eq_true, gate_or, decide_eq_true_eq, capped_eq]
  constructor
  · rintro ⟨h,j,_,hj⟩
    have he : tally j = x.length := by omega
    refine ⟨j, ?_⟩
    unfold unary
    rw [he]
    clear * - h
    induction x with
    | nil => rfl
    | cons a l ih =>
      simp only [List.all_cons, Bool.and_eq_true, id_eq] at h
      rw [List.length_cons, List.replicate_succ, ih h.2, h.1]
  · rintro ⟨j,rfl⟩
    have h : j ≤ tally j := tally_strict.id_le j
    constructor
    · simp [unary]
    · refine ⟨j, ?_, ?_⟩ <;> simp [unary]
      omega

/-- Exact partial sum of 1/(r·2^r), represented without rounding. -/
def logSum : ℕ → ℕ × ℕ
  | 0 => (0,1)
  | r+1 =>
    let (a,b) := logSum r
    let d := (r+1)*2^(r+1)
    (a*d+b,b*d)

/-- The top uses 2m terms; for the inner fan-in the longer expansion
provably recovers the exact logarithmic floor for all sufficiently large m. -/
def terms (m scale : ℕ) := if scale = 1 then 2*m else 256*m

def fan (m scale : ℕ) :=
  let (a,b) := logSum (terms m scale)
  scale * 2^m * a / b

def rankWith (m v w : ℕ) (blocks : List ℕ) (r : ℕ) : ℕ :=
  let path := match blocks with
    | [] => 0
    | a :: bs => bs.foldl (fun rank b => rank*w + b%w) (a%v)
  path*m + r

def leafRank (m : ℕ) := rankWith m (fan m 1) (fan m m)

/-- Deterministic bottom predicate. The top k gates are the k witness
blocks, not part of this computation. The last gate is OR of negated
leaves when k is even, AND of positive leaves when k is odd. -/
def bottom (k : ℕ) (x : Input) (blocks : List ℕ) (A : Tape) : Bool :=
  let t := x.length
  let m := t / (8*(k+1))
  let pol := decide (k%2 = 0)
  if acceptsSupport x && decide (2 ≤ m) then
    gate pol (fun r =>
      let q := 2^t - 1 + leafRank m blocks r % 2^t
      if pol then !(A q) else A q) m
  else false

/-- A finite two-stack bit machine. Both stacks use the least significant
bit as the top. The program is a list of paired instructions, with 0
marking the end. PC, stack words, input and block access are bounded by
the clock. 0 rejects, 1 accepts, 2/3 push, 4 pops and branches, 5 swaps,
6 branches on the input, 7 on a fixed witness tape, 8 on an oracle
answer, 9 jumps, 10 tests the input boundary. Instruction 7 encodes
(tape, true PC) in its argument: stack a addresses a bit on that tape
without consuming either stack. A false branch always falls through. -/
def fetch : ℕ → ℕ → ℕ
  | 0, code => if code = 0 then 0 else (code-1).unpair.1
  | pc+1, code => if code = 0 then 0 else fetch pc (code-1).unpair.2

def execute (code p : ℕ) (x : Input) (blocks : List ℕ) (A : Tape) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, pc, a, b =>
    let (op,arg) := (fetch pc code).unpair
    let go := fun y z w => execute code p x blocks A fuel (y % (p+1)) (z % 2^p) (w % 2^p)
    let branch := fun c : Bool => go (if c then arg else pc+1) a b
    match op with
    | 1 => true
    | 2 => go (pc+1) (2*a) b
    | 3 => go (pc+1) (2*a+1) b
    | 4 => go (if a.testBit 0 then arg else pc+1) (a/2) b
    | 5 => go (pc+1) b a
    | 6 => branch (x[a]?.getD false)
    | 7 =>
      let (tape,dest) := arg.unpair
      go (if (blocks[tape]?.getD 0).testBit a then dest else pc+1) a b
    | 8 => branch (A a)
    | 9 => go arg a b
    | 10 => branch (decide (a < x.length))
    | _ => false

theorem execute_witness (code p : ℕ) (x : Input) (bs : List ℕ) (A : Tape)
    (fuel pc a b tape dest : ℕ) (hop : fetch pc code = Nat.pair 7 (Nat.pair tape dest))
    (ha : a < 2^p) (hb : b < 2^p) (hp : pc < p) (hd : dest ≤ p) :
    execute code p x bs A (fuel+1) pc a b =
      execute code p x bs A fuel (if (bs[tape]?.getD 0).testBit a then dest else pc+1) a b := by
  rw [execute,hop]
  simp only [Nat.unpair_pair,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  rw [Nat.mod_eq_of_lt (by split <;> omega)]

/-- A true read from tape zero jumps to the read on tape one. The false
read there falls through, with arbitrary stack b still available. -/
theorem two_witness_reads (code p : ℕ) (x : Input) (A : Tape) (fuel b : ℕ)
    (h₀ : fetch 0 code = Nat.pair 7 (Nat.pair 0 2))
    (h₂ : fetch 2 code = Nat.pair 7 (Nat.pair 1 4)) (hp : 4 ≤ p) (hb : b < 2^p) :
    execute code p x [1,0] A (fuel+2) 0 0 b = execute code p x [1,0] A fuel 3 0 b := by
  rw [execute_witness _ _ _ _ _ _ _ _ _ _ _ h₀ (by positivity) hb (by omega) (by omega)]
  exact execute_witness _ _ _ _ _ _ _ _ _ _ _ h₂ (by positivity) hb (by omega) hp

theorem witness_fields (code pc : ℕ) :
    (fetch pc code).unpair.2.unpair.1 ≤ code ∧ (fetch pc code).unpair.2.unpair.2 ≤ code := by
  have h : fetch pc code ≤ code := by
    induction pc generalizing code with
    | zero =>
      rw [fetch]; split
      · exact Nat.zero_le _
      · exact (Nat.unpair_left_le _).trans (Nat.sub_le ..)
    | succ pc ih =>
      rw [fetch]; split
      · exact Nat.zero_le _
      · exact (ih _).trans ((Nat.unpair_right_le _).trans (Nat.sub_le ..))
  have h' := (Nat.unpair_right_le _).trans h
  exact ⟨(Nat.unpair_left_le _).trans h',(Nat.unpair_right_le _).trans h'⟩

structure Machine where
  exponent : ℕ
  code : ℕ
  negate : Bool

def clock (V : Machine) (t : ℕ) := (t+2)^(V.exponent+1)

def restrict (p : ℕ) (A : Tape) : Tape := fun q => if q < 2^p-1 then A q else false

/-- Fixed deterministic verifier programs include the constant and the
uniform polynomial arithmetic procedures for the two bottom predicates. -/
def driver (code p k : ℕ) (x : Input) (bs : List ℕ) (B : Tape) : Bool :=
  match code with
    | 0 => true
    | 1 => bottom k x bs B
    | 2 => acceptsSupport x && !(bottom k x bs B)
    | c+3 => execute c p x bs B p 0 0 0

/-- The low program bit permits ignoring the witness tapes, including
their count. This embeds deterministic computations at every level. -/
def verify (V : Machine) (k : ℕ) (x : Input) (bs : List ℕ) (A : Tape) : Bool :=
  let p := clock V x.length
  let B := restrict p A
  let run := driver (V.code/2) p
  let out := if V.code%2 = 0 then run k x bs B else run 0 x [] B
  if V.negate then !out else out

def blocks (p : ℕ) (f : List ℕ → Bool) : ℕ → Bool → List ℕ → Bool
  | 0, _, bs => f bs
  | k+1, pol, bs => gate pol (fun a => blocks p f k (!pol) (bs ++ [a])) (2^p)

theorem blocks_dual (p : ℕ) (f : List ℕ → Bool) (k : ℕ) (pol : Bool) (bs : List ℕ) :
    blocks p (fun b => !(f b)) k (!pol) bs = !(blocks p f k pol bs) := by
  induction k generalizing pol bs with
  | zero => rfl
  | succ k ih => rw [blocks,blocks,← gate_dual]; simp only [ih]

theorem blocks_const (p k : ℕ) (b pol : Bool) (bs : List ℕ) :
    blocks p (fun _ => b) k pol bs = b := by
  induction k generalizing pol bs with
  | zero => rfl
  | succ k ih => rw [blocks]; simp only [ih]; exact gate_const _ _ _ (by positivity)

def answer (V : Machine) (k : ℕ) (pol : Bool) (A : Tape) (x : Input) :=
  blocks (clock V x.length) (fun bs => verify V k x bs A) k pol []

def level (A : Tape) (k : ℕ) (pol : Bool) : Set Language :=
  {L | ∃ V, ∀ x, x ∈ L ↔ answer V k pol A x = true}

def hierarchy (A : Tape) : Set Language := {L | ∃ k pol, L ∈ level A k pol}

def collapse (A : Tape) := ∃ k pol, hierarchy A = level A k pol

theorem level_compl {A : Tape} {k : ℕ} {pol : Bool} {L : Language} (h : L ∈ level A k pol) :
    Lᶜ ∈ level A k (!pol) := by
  obtain ⟨V,h⟩ := h
  let V' := {V with negate := !V.negate}
  have hv (x bs) : verify V' k x bs A = !(verify V k x bs A) := by
    cases V with | mk e c b => cases b <;> simp [verify, V', clock]
  refine ⟨V', fun x => ?_⟩
  rw [Set.mem_compl_iff,h]
  unfold answer
  simp only [hv,blocks_dual]
  change (¬ _ = true) ↔ (!blocks (clock V x.length) _ k pol []) = true
  simp

theorem all_level (A : Tape) (k : ℕ) (pol : Bool) : Set.univ ∈ level A k pol := by
  refine ⟨⟨0,0,false⟩, fun x => ?_⟩
  simp [answer,verify,driver,blocks_const]

theorem deterministic_lift {A : Tape} {pol : Bool} {L : Language} (h : L ∈ level A 0 pol)
    (k : ℕ) (q : Bool) : L ∈ level A k q := by
  obtain ⟨V,h⟩ := h
  let V' := {V with code := 2*(V.code/2)+1}
  have he (x bs) : verify V' k x bs A = verify V 0 x [] A := by
    have hd : (2*(V.code/2)+1)/2 = V.code/2 := by omega
    simp [verify,V',hd,clock]
  refine ⟨V',fun x => ?_⟩
  rw [h]
  simp only [answer,he,blocks_const,blocks]

/-- One fixed program defines the positive language, on every oracle. -/
def positive : Machine := ⟨0,2,false⟩
def left (A : Tape) (k : ℕ) : Language := {x | answer positive k true A x = true}
def right (A : Tape) (k : ℕ) := support \ left A k

theorem left_subset (A : Tape) (k : ℕ) : left A k ⊆ support := by
  intro x hx
  by_contra hn
  have h := Bool.eq_false_iff.mpr (mt (support_spec x).mp hn)
  change answer positive k true A x = true at hx
  simp [answer,verify,driver,positive,bottom,h,blocks_const] at hx

theorem left_member (A : Tape) (k : ℕ) : left A k ∈ level A k true :=
  ⟨positive, fun _ => Iff.rfl⟩

def negative : Machine := ⟨0,4,false⟩

theorem right_member (A : Tape) (k : ℕ) : right A k ∈ level A k false := by
  refine ⟨negative, fun x => ?_⟩
  change (x ∈ support ∧ ¬ answer positive k true A x = true) ↔
    answer negative k false A x = true
  by_cases h : x ∈ support
  · have he (bs) : verify negative k x bs A = !(verify positive k x bs A) := by
      simp [verify,driver,positive,negative,(support_spec x).mpr h,clock]
    have hh : answer negative k false A x = !(answer positive k true A x) := by
      unfold answer
      simp only [he]
      exact blocks_dual _ _ _ true _
    simp [h,hh]
  · have he := Bool.eq_false_iff.mpr (mt (support_spec x).mp h)
    simp [h,answer,negative,verify,driver,he,blocks_const]

#print axioms right_member

end Oracle.PH
