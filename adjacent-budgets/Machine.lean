module
public import Inversion
public import Mathlib.Data.Nat.Pairing

@[expose] public section
namespace Adjacent.Machine
open Finset Filter Layout Protocol Adjacent.Uniform
open scoped Classical
noncomputable section

/-- Four binary stacks, a read-once tape, and finite control. The instruction
at label i is the i-th entry in a paired list. Missing entries halt. -/
structure State where
  pc : ℕ
  used : ℕ
  stack : Fin 4 → List Bool

def entry (p : ℕ) (i : ℕ) := ((fun z : ℕ => z.unpair.2)^[i] p).unpair.1

def start (n : ℕ) (x : List Bool) : State :=
  ⟨1,0,fun i => if i = 1 then List.replicate n true else if i = 2 then x else []⟩

def step (p : ℕ) (tape : ℕ → Bool) (z : State) : State :=
  if z.pc = 0 then z else
  let op := (entry p (z.pc-1)).unpair
  let i : Fin 4 := ⟨op.1 / 6 % 4,Nat.mod_lt _ (by decide)⟩
  let next := op.2.unpair
  let branch := fun b : Bool => if b then next.1 else next.2
  let push := fun b => {z with pc := next.1,stack := Function.update z.stack i (b :: z.stack i)}
  match op.1 % 6 with
  | 1 => push false
  | 2 => push true
  | 3 => {z with pc := branch ((z.stack i).headD false),
                 stack := Function.update z.stack i (z.stack i).tail}
  | 4 => {z with pc := branch (z.stack i).isEmpty}
  | 5 => {z with pc := branch (tape z.used), used := z.used+1}
  | _ => {z with pc := 0}

def execute (p n : ℕ) (x : List Bool) (tape : ℕ → Bool) (time : ℕ) :=
  (step p tape)^[time] (start n x)

def output (p n : ℕ) (x : List Bool) (tape : ℕ → Bool) (time : ℕ) :=
  let z := execute p n x tape time
  if z.pc = 0 then some (z.stack 0) else none

theorem stable {p n t u : ℕ} {x y : List Bool} {tape : ℕ → Bool}
    (h : output p n x tape t = some y) (htu : t ≤ u) : output p n x tape u = some y := by
  have halt : (execute p n x tape t).pc = 0 := by
    by_contra bad
    simp [output,bad] at h
  have eq : execute p n x tape u = execute p n x tape t := by
    induction u,htu using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      change (step p tape)^[k+1] _ = _
      rw [Function.iterate_succ_apply']
      change step p tape (execute p n x tape k) = _
      rw [ih,step,ite_eq_left halt]
  unfold output
  rw [eq]
  exact h

theorem usage (p n : ℕ) (x : List Bool) (tape : ℕ → Bool) (t : ℕ) :
    (execute p n x tape t).used ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    change ((step p tape)^[t+1] _).used ≤ _
    rw [Function.iterate_succ_apply']
    change (step p tape (execute p n x tape t)).used ≤ _
    generalize execute p n x tape t = z at ih ⊢
    simp only [step]
    split
    · omega
    split <;> dsimp <;> omega

def clock (e n : ℕ) := (n+2)^e

def PolyLength (len : ℕ → ℕ) := ∃ e, ∀ n, len n ≤ clock e n

def front (k : ℕ) (tape : ℕ → Bool) : Word k := fun i => tape i.val
def tapeOf {k : ℕ} (w : Word k) (i : ℕ) := if h : i < k then w ⟨i,h⟩ else false

@[simp] theorem front_tape {k : ℕ} (w : Word k) : front k (tapeOf w) = w := by
  funext i; simp [front,tapeOf]

/-- One machine and one clock, required to work on all tapes including
all possible continuations of the finite seed. -/
def Computed (input seed out : ℕ → ℕ)
    (f : ∀ n, Word (input n) → Word (seed n) → Word (out n)) :=
  ∃ p e, ∀ n x tape, output p n (List.ofFn x) tape (clock e n) =
    some (List.ofFn (f n x (front (seed n) tape)))

def Generated (a l : ℕ → ℕ) (f : ∀ n, Word (a n) → Word (l n)) :=
  ∃ p e, ∀ n tape, output p n [] tape (clock e n) = some (List.ofFn (f n (front (a n) tape)))

/-- A single program on unary input supplies the length as the size of its
output. No bound on the time of an arbitrary length program is implicit. -/
def ComputableLength (l : ℕ → ℕ) :=
  ∃ p, ∀ n, ∃ t y, output p n [] (fun _ => false) t = some y ∧ y.length = l n

theorem generated_length {a l : ℕ → ℕ} {f : ∀ n, Word (a n) → Word (l n)}
    (hf : Generated a l f) : ComputableLength l := by
  obtain ⟨p,e,hp⟩ := hf
  exact ⟨p,fun n => ⟨clock e n,_,hp n (fun _ => false),List.length_ofFn⟩⟩

structure Map where
  seed : ℕ → ℕ
  length : ℕ → ℕ
  eval : ∀ n, Word (seed n) → Word (length n)
  seed_bound : PolyLength seed
  seed_computable : ComputableLength seed
  out_bound : PolyLength length
  uniform : Generated seed length eval

theorem Map.lengths (f : Map) :
    ComputableLength f.seed ∧ ComputableLength f.length :=
  ⟨f.seed_computable,generated_length f.uniform⟩

#print axioms Map.lengths

def tag (s : ℕ) (x : List Bool) : Word s := fun i =>
  if i.val = x.length then true else x[i.val]?.getD false

theorem tag_read {s : ℕ} (x : List Bool) (h : x.length < s) :
    (List.ofFn (tag s x)).take x.length = x := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left h.le]
  intro i _ hi
  simp [tag,hi.ne,List.getElem?_eq_getElem hi]

theorem tag_injective {s : ℕ} {x y : List Bool} (hx : x.length < s) (hy : y.length < s)
    (eq : tag s x = tag s y) : x = y := by
  have bound : ∀ a b : List Bool, b.length < s → tag s a = tag s b → b.length ≤ a.length := by
    intro a b hb h
    by_contra! lt
    have bad := congrFun h ⟨b.length,hb⟩
    simp [tag,lt.ne',List.getElem?_eq_none lt.le] at bad
  have len := Nat.le_antisymm (bound y x hx eq.symm) (bound x y hy eq)
  calc
    x = (List.ofFn (tag s x)).take x.length := (tag_read x hx).symm
    _ = y := by rw [eq,len,tag_read _ hy]

def numeral (i : ℕ) : List Bool := List.replicate i true ++ [false]
def variableCode (i : ℕ) : List Bool := [true,true] ++ numeral i
def constrain : List Bool → ℕ → List Bool
  | [],_ => []
  | b :: xs,i => variableCode i ++ (if b then [] else [true,false]) ++ [false,false] ++
      constrain xs (i+1)

/-- A verifier's primary inputs occupy the first variables. The postfix
suffix conjoins all their literals. The remaining variables are witnesses. -/
def compileInput (x body : List Bool) : List Bool :=
  numeral (x.length + body.length) ++ body ++ constrain x 0

/-- Three instructions at the outer program level: run a tape sampler;
run a deterministic machine on a finite input at a length-paired parameter;
or concatenate a uniform verifier formula with its sampled input constraints.
In the third case two half-clocks cover both simulations. -/
def dispatch (s n : ℕ) (x : Word s) (opcode prog : ℕ) : Option (List Bool) :=
  match opcode with
  | 0 => output prog n [] (tapeOf x) s
  | 1 =>
    let z := (n-1).unpair
    if z.2 ≤ s then output prog z.1 (List.ofFn (front z.2 (tapeOf x))) (fun _ => false) s
    else none
  | v+2 =>
    match output prog n [] (tapeOf x) (s/2), output v n [] (fun _ => false) (s/2) with
    | some data,some body =>
      if 16*(1+data.length)^2 ≤ s then some (compileInput data body) else none
    | _,_ => none

def universal : Hash.Simulator := fun s program n x =>
  let op := (program-1).unpair
  match dispatch s n x op.1 op.2 with
  | none => fun _ => false
  | some y => if y.length < s then tag s y else fun _ => false

theorem universal_code (s n op p : ℕ) (x : Word s) (y : List Bool)
    (e : dispatch s n x op p = some y) (len : y.length < s) :
    universal s (Nat.pair op p + 1) n x = tag s y := by
  simp only [universal,Nat.add_sub_cancel,Nat.unpair_pair,e,ite_eq_left len]

theorem dominates {a : ℕ → ℕ} (ha : PolyLength a) :
    ∃ d, ∀ n ≥ 2, a n < n^d := by
  obtain ⟨e,h⟩ := ha
  refine ⟨2*e+1,fun n hn => ?_⟩
  have le : n+2 ≤ n^2 := by nlinarith
  apply lt_of_le_of_lt (h n)
  unfold clock
  apply lt_of_le_of_lt (Nat.pow_le_pow_left le e)
  rw [← pow_mul]
  exact Nat.pow_lt_pow_right hn (Nat.lt_succ_self _)

/-- The bounded evaluator agrees with every fixed uniform map on all
sufficiently padded lengths, independently of unused seed bits. -/
theorem universal_representation (f : Map) :
    ∃ p d : ℕ, ∀ n ≥ 2, ∀ s ≥ n^d,
      p+1 ≤ s ∧ n ≤ s ∧ f.seed n < s ∧ f.length n < s ∧
      ∀ x : Word s, universal s (p+1) n x =
        tag s (List.ofFn (f.eval n (front (f.seed n) (tapeOf x)))) := by
  obtain ⟨p,e,hp⟩ := f.uniform
  obtain ⟨a,ha⟩ := dominates f.seed_bound
  obtain ⟨l,hl⟩ := dominates f.out_bound
  obtain ⟨k,hk⟩ := dominates (a := clock e) ⟨e,fun _ => le_rfl⟩
  let code := Nat.pair 0 p
  let d := code+1+a+l+k
  refine ⟨code,d,fun n hn s hs => ?_⟩
  have extend : ∀ i ≤ d, n^i ≤ s := fun i h => (Nat.pow_le_pow_right (by omega) h).trans hs
  have prog : code+1 ≤ s := Nat.lt_two_pow_self.le.trans
    ((Nat.pow_le_pow_left hn _).trans (extend _ (by unfold d; omega)))
  have len : f.length n < s := (hl n hn).trans_le (extend _ (by unfold d; omega))
  have ht : clock e n ≤ s := (hk n hn).le.trans (extend _ (by unfold d; omega))
  refine ⟨prog,(Nat.le_self_pow (by unfold d; omega : d ≠ 0) _).trans hs,
    (ha n hn).trans_le (extend _ (by unfold d; omega)),len,fun x => ?_⟩
  exact universal_code s n 0 p x _ (stable (hp n (tapeOf x)) ht) (by simpa using len)

#print axioms tag_injective
#print axioms usage
#print axioms universal_representation
end
end Adjacent.Machine
