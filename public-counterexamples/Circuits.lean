module
public import Binary
@[expose] public section

namespace Public

/-- Unary size indices. Polynomials are built uniformly, not merely bounded pointwise. -/
inductive Poly : (ℕ → ℕ) → Prop
  | size : Poly (fun n => n)
  | const (k : ℕ) : Poly (fun _ => k)
  | add {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)
  | pow {f} : Poly f → (a : ℕ) → Poly (fun n => (f n)^a)

theorem Poly.comp {f g} (hf : Poly f) (hg : Poly g) : Poly (fun n => f (g n)) := by
  induction hf with
  | size => exact hg
  | const k => exact const k
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b
  | pow _ a h => exact h.pow a

theorem Poly.tape (c : ℕ) : Poly (tapes c) := (const 20).mul (size.pow _)

abbrev Pair (n : ℕ) := Word n × Word n
abbrev Ty := ℕ → Type
abbrev ProdTy (X Y : Ty) : Ty := fun n => X n × Y n
abbrev Bit : Ty := fun _ => Bool
abbrev Strings : Ty := fun _ => Prefix
abbrev Arr (X Y : Ty) := ∀ n, X n → Y n

def bits {n : ℕ} (z : Pair n) := List.ofFn z.1 ++ List.ofFn z.2

def fits {n : ℕ} (p : Prefix) (z : Pair n) : Bool :=
  decide ((bits z).take p.length = p.reverse)

def nextBit {n : ℕ} (p : Prefix) (z : Pair n) : Bool := ((bits z)[p.length]?).getD false


def splitPair (n : ℕ) (p : Prefix) : Pair n :=
  (readWord n (p.reverse.take n), readWord n (p.reverse.drop n))

theorem split_bits_pair {n : ℕ} (z : Pair n) : splitPair n (bits z).reverse = z := by
  have rd (x : Word n) : readWord n (List.ofFn x) = x := by
    funext i; simp [readWord,i.isLt]
  unfold splitPair bits
  rw [List.reverse_reverse, List.take_left' (by simp), List.drop_left' (by simp),rd,rd]

theorem fits_full {n : ℕ} {p : Prefix} {z : Pair n} (hp : p.length = 2*n)
    (h : fits p z) : splitPair n p = z := by
  have l : (bits z).length = 2*n := by simp [bits,two_mul]
  simp only [fits,decide_eq_true_eq,hp,← l,List.take_length] at h
  rw [← split_bits_pair z, h, List.reverse_reverse]

theorem fits_step {n : ℕ} {p : Prefix} {z : Pair n} (hp : p.length < 2*n)
    (h : fits p z) : fits (nextBit p z :: p) z := by
  have l : p.length < (bits z).length := by simpa [bits,two_mul] using hp
  simp only [fits,decide_eq_true_eq] at *
  simp [List.take_succ_eq_append_getElem l,h,nextBit,List.getElem?_eq_getElem l]

/-- Effective capacity of the four banks of a padded binary circuit. -/
theorem Poly.power {f} (h : Poly f) : ∃ a N : ℕ, ∀ n, N ≤ n → f n ≤ n^a := by
  induction h with
  | size => exact ⟨1,0,by simp⟩
  | const k => exact ⟨1,k,by simp⟩
  | add h g a b =>
    obtain ⟨i,s,hi⟩ := a; obtain ⟨j,t,hj⟩ := b
    refine ⟨max i j+1,s+t+2,fun n hn => ?_⟩
    rw [pow_succ]
    have n2 : 2 ≤ n := by omega
    have x := (hi n (by omega)).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
    have y := (hj n (by omega)).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
    simpa only [Nat.mul_two] using (Nat.add_le_add x y).trans
      (by simpa only [Nat.mul_two] using Nat.mul_le_mul_left (n^max i j) n2 : _ ≤ n^max i j * n)
  | mul h g a b =>
    obtain ⟨i,s,hi⟩ := a; obtain ⟨j,t,hj⟩ := b
    refine ⟨i+j,s+t,fun n hn => ?_⟩
    rw [pow_add]; exact Nat.mul_le_mul (hi n (by omega)) (hj n (by omega))
  | pow _ k a =>
    obtain ⟨i,s,hi⟩ := a
    exact ⟨i*k,s,fun n hn => by rw [pow_mul]; exact Nat.pow_le_pow_left (hi n hn) k⟩

open Public.Stream in
theorem Poly.limit {m} (h : Poly m) : Poly (fun n => codeLimit (m n)) := by
  have w : Poly (fun n => width (m n)) := ((h.add (.const 1)).add (h.add (.const 1))).add (.const 1)
  have b := Poly.const B
  have sp : Poly (fun n => span (m n)) := w.mul b
  have s : Poly (fun n => space (m n)) := b.add (b.add (h.mul sp))
  have r : Poly (fun n => reserve (m n)) := (Poly.const 1).add (h.mul s)
  have seg : Poly (fun n => segmentCost (m n) (reserve (m n))) :=
    ((Poly.const 2).mul b).add (b.mul (((Poly.const 4).mul
      (((b.add (w.mul b)).add (r.add h)).add b)).add (.const 4)))
  exact (Poly.const 2).add (h.mul (((h.add (.const 1)).mul (w.mul seg)).add seg))

structure Capacity (m : ℕ → ℕ) where
  a : ℕ
  ha : 2 ≤ a
  start : ℕ
  room : ∀ n, start ≤ n → 2 ≤ n ∧ m n + Stream.codeLimit (m n) ≤ Binary.slots (n^a)

theorem Poly.capacity {m} (h : Poly m) : Nonempty (Capacity m) := by
  obtain ⟨i,N,hi⟩ := ((((Poly.const 4).mul (h.add h.limit))).add (.const 1)).power
  refine ⟨i+2,by omega,N+2,fun n hn => ⟨by omega,?_⟩⟩
  have e := (hi n (by omega)).trans (Nat.pow_le_pow_right (by omega) (by omega : i ≤ i+2))
  unfold Binary.slots; omega


/-- Two stacks with finite control and a write-only output stream. A transition
can replace each top by a bounded word; the bound is finite since the table is.
The input of the circuit generator is the unary length only. -/
structure Generator where
  states : ℕ
  initial : Fin states
  transition : Fin states → Option Bool → Option Bool → Fin states × Prefix × Prefix × Option Bool

abbrev Generator.State (M : Generator) := Fin M.states × Prefix × Prefix × Prefix

def Generator.move (M : Generator) (s : M.State) : M.State :=
  let (st,left,right,out) := s
  let (st',l,r,b) := M.transition st left.head? right.head?
  (st',l ++ left.tail,r ++ right.tail,b.toList ++ out)

def Generator.print (M : Generator) (n t : ℕ) : Prefix :=
  (Nat.repeat M.move t (M.initial,List.replicate n true,[],[])).2.2.2.reverse

theorem Generator.length (M : Generator) (n t : ℕ) : (M.print n t).length ≤ t := by
  have bound (s : M.State) : (Nat.repeat M.move t s).2.2.2.length ≤ t + s.2.2.2.length := by
    induction t generalizing s with
    | zero => simp [Nat.repeat]
    | succ t ih =>
      have one (z : M.State) : (M.move z).2.2.2.length ≤ 1 + z.2.2.2.length := by
        simp only [move,List.length_append]; exact Nat.add_le_add_right Option.length_toList_le _
      rw [Nat.repeat]
      apply (one _).trans; have := ih s; omega
  simpa [print] using bound (M.initial,List.replicate n true,[],[])

/-- Straight-line NAND circuits. Indices in the working list count from the
most recently created wire. Out of range ports denote the constant zero. -/
inductive Gate
  | nand (i j : ℕ)
  | emit (i : ℕ)

def unary (i : ℕ) := List.replicate i true ++ [false]

def Gate.code : Gate → Prefix
  | .nand i j => false :: (unary i ++ unary j)
  | .emit i => true :: unary i

def Gate.step (s : Prefix × Prefix) : Gate → Prefix × Prefix
  | .nand i j => ((!(s.1.getD i false && s.1.getD j false)) :: s.1,s.2)
  | .emit i => (s.1,s.1.getD i false :: s.2)

def evaluate (g : List Gate) (xs : Prefix) : Prefix :=
  (g.foldl Gate.step (xs,[])).2.reverse

/-- Fixed wire layouts. A variable string has a self-delimiting bit code;
option tags are explicit. There is no arbitrary encoding function for a gate. -/
inductive Layout : {X : Ty} → Arr X Strings → Prop
  | word {b} : Poly b → Layout (X := fun n => Word (b n)) (fun _ x => List.ofFn x)
  | bool : Layout (X := Bit) (fun _ x => [x])
  | unit : Layout (X := fun _ => Unit) (fun _ _ => [])
  | string : Layout (X := Strings) (fun _ x => x.flatMap (fun b => [true,b]) ++ [false])
  | pair {X Y} {f : Arr X Strings} {g : Arr Y Strings} : Layout f → Layout g →
      Layout (X := ProdTy X Y) (fun n z => f n z.1 ++ g n z.2)
  | array {X k} {f : Arr X Strings} : Layout f → Poly k →
      Layout (X := fun n => Fin (k n) → X n) (fun n z => (List.ofFn z).flatMap (f n))
  | opt {X} {f : Arr X Strings} : Layout f →
      Layout (X := fun n => Option (X n)) (fun n z => z.isSome :: (z.toList.flatMap (f n)))

/-- A fixed polynomial-clocked generator prints the entire gate and output
list. The output layout is prefix-free; trailing output bits may be padding. -/
def Uniform {X Y : Ty} (f : Arr X Y) :=
  ∃ (input : Arr X Strings) (output : Arr Y Strings), Layout input ∧ Layout output ∧
  ∃ (M : Generator) (t : ℕ → ℕ), Poly t ∧ ∀ n, ∃ g : List Gate,
    M.print n (t n) = g.flatMap Gate.code ∧
    ∀ x, List.IsPrefix (output n (f n x)) (evaluate g (input n x))

theorem Uniform.gates {X Y : Ty} {f : Arr X Y} (h : Uniform f) :
    ∃ (input : Arr X Strings) (output : Arr Y Strings), Layout input ∧ Layout output ∧
    ∃ (M : Generator) (t : ℕ → ℕ), Poly t ∧ ∀ n, ∃ g : List Gate, g.length ≤ t n ∧
      M.print n (t n) = g.flatMap Gate.code ∧
      ∀ x, List.IsPrefix (output n (f n x)) (evaluate g (input n x)) := by
  obtain ⟨i,o,hi,ho,M,t,pt,h⟩ := h
  refine ⟨i,o,hi,ho,M,t,pt,fun n => ?_⟩
  obtain ⟨g,hg,r⟩ := h n
  have b := M.length n (t n)
  rw [hg] at b
  refine ⟨g,le_trans ?_ b,hg,r⟩
  clear hg b r
  induction g with
  | nil => simp
  | cons x xs ih => cases x <;> simp only [List.flatMap_cons,Gate.code,List.length_cons,List.length_append] <;> omega

/-- Neither the parsing of the generator stream nor the choice of the
output prefix can carry nonuniform advice. -/
private theorem unary_cancel {i j : ℕ} {u v : Prefix}
    (h : unary i ++ u = unary j ++ v) : i = j ∧ u = v := by
  induction i generalizing j with
  | zero => cases j <;> simp_all [unary,List.replicate_succ]
  | succ i ih =>
    cases j with
    | zero => simp [unary,List.replicate_succ] at h
    | succ j =>
      have t : unary i ++ u = unary j ++ v := by simpa [unary,List.replicate_succ] using h
      exact ⟨congrArg Nat.succ (ih t).1,(ih t).2⟩

theorem Gate.unique : Function.Injective (fun xs : List Gate => xs.flatMap Gate.code) := by
  intro xs ys h
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => cases y <;> simp [code] at h
  | cons x xs ih =>
    cases ys with
    | nil => cases x <;> simp [code] at h
    | cons y ys =>
      cases x <;> cases y <;> simp [code] at h
      · obtain ⟨rfl,rest⟩ := unary_cancel h
        obtain ⟨rfl,t⟩ := unary_cancel rest
        rw [ih t]
      · obtain ⟨rfl,t⟩ := unary_cancel h
        rw [ih t]

def SelfDelimiting {A : Type} (f : A → Prefix) :=
  ∀ x y u v, f x ++ u = f y ++ v → x = y ∧ u = v

private theorem array_cancel {A : Type} {f : A → Prefix} (h : SelfDelimiting f)
    (xs ys : List A) (len : xs.length = ys.length) (u v : Prefix)
    (e : xs.flatMap f ++ u = ys.flatMap f ++ v) : xs = ys ∧ u = v := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      simp only [List.flatMap_cons,List.append_assoc] at e
      obtain ⟨rfl,rest⟩ := h x y _ _ e
      obtain ⟨rfl,rfl⟩ := ih ys (Nat.succ.inj len) rest
      exact ⟨rfl,rfl⟩

theorem Layout.unique {X : Ty} {f : Arr X Strings} (h : Layout f) (n : ℕ) :
    SelfDelimiting (f n) := by
  induction h with
  | word =>
    intro x y u v e
    have t := List.append_inj e (by simp)
    exact ⟨List.ofFn_injective t.1,t.2⟩
  | bool => intro x y u v e; simpa using e
  | unit => intro x y u v e; exact ⟨Subsingleton.elim _ _,e⟩
  | string =>
    intro x y u v e
    induction x generalizing y with
    | nil => cases y <;> simp_all
    | cons b xs ih =>
      cases y with
      | nil => simp at e
      | cons a ys =>
        simp at e
        obtain ⟨rfl,rfl⟩ := ih ys (by simpa using e.2)
        exact ⟨by rw [e.1],rfl⟩
  | pair _ _ hf hg =>
    rintro ⟨x,x'⟩ ⟨y,y'⟩ u v e
    simp only [List.append_assoc] at e
    obtain ⟨rfl,rest⟩ := hf x y _ _ e
    obtain ⟨rfl,rfl⟩ := hg x' y' u v rest
    exact ⟨rfl,rfl⟩
  | array _ _ hf =>
    intro x y u v e
    obtain ⟨w,rfl⟩ := array_cancel hf (List.ofFn x) (List.ofFn y) (by simp) u v e
    exact ⟨List.ofFn_injective w,rfl⟩
  | opt _ hf =>
    intro x y u v e
    cases x <;> cases y <;> simp at e ⊢
    · exact e
    · exact hf _ _ _ _ e

theorem Uniform.execution {X Y : Ty} {f : Arr X Y} (h : Uniform f) :
    ∃ (input : Arr X Strings) (output : Arr Y Strings), Layout input ∧ Layout output ∧
    ∃ (M : Generator) (t : ℕ → ℕ), Poly t ∧ ∀ n, ∃ g : List Gate,
      M.print n (t n) = g.flatMap Gate.code ∧ g.length ≤ t n ∧
      (∀ g' : List Gate, M.print n (t n) = g'.flatMap Gate.code → g' = g) ∧
      ∀ x y, List.IsPrefix (output n y) (evaluate g (input n x)) ↔ y = f n x := by
  obtain ⟨i,o,hi,ho,M,t,pt,r⟩ := h.gates
  refine ⟨i,o,hi,ho,M,t,pt,fun n => ?_⟩
  obtain ⟨g,b,hg,k⟩ := r n
  refine ⟨g,hg,b,fun _ e => Gate.unique (e.symm.trans hg),fun x y => ⟨?_,?_⟩⟩
  · rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩ := k x
    exact (ho.unique n _ _ u v (hu.trans hv.symm)).1
  · rintro rfl; exact k x

open Public.Stream

abbrev Tasks : Ty := fun _ => List Job

/-- Uniform blocks. The additional word instructions are explicit bounded
loops: literal wiring, slice/concatenate, prefix masking, and the layer printer.
The latter is allowed only with simultaneous polynomial bounds on the number
of rows, port indices, program lengths and number of input wires. -/
inductive Circuit : {X Y : Ty} → Arr X Y → Prop
  | gate {X Y} {f : Arr X Y} : Uniform f → Circuit f
  | ident {X} : Circuit (X := X) (Y := X) (fun _ x => x)
  | fst {X Y} : Circuit (X := ProdTy X Y) (Y := X) (fun _ x => x.1)
  | snd {X Y} : Circuit (X := ProdTy X Y) (Y := Y) (fun _ x => x.2)
  | pair {X Y Z} {f : Arr X Y} {g : Arr X Z} : Circuit f → Circuit g →
      Circuit (Y := ProdTy Y Z) (fun n x => (f n x,g n x))
  | comp {X Y Z} {f : Arr X Y} {g : Arr Y Z} : Circuit g → Circuit f →
      Circuit (X := X) (Y := Z) (fun n x => g n (f n x))
  | shift {X Y} {f : Arr X Y} {q} : Circuit f → Poly q →
      Circuit (X := fun n => X (q n)) (Y := fun n => Y (q n)) (fun n => f (q n))
  | header : Circuit (X := Word) (Y := Strings) (fun _ => Binary.header)
  | blank : Circuit (X := fun _ => Unit) (Y := Word) (fun _ _ _ => false)
  | emptyHeader {X} : Circuit (X := X) (Y := Strings) (fun _ _ => [])
  | print {X t} (M : Generator) : Poly t → Circuit (X := X) (Y := Strings) (fun n _ => M.print n (t n))
  | concat {X} {f g : Arr X Strings} : Circuit f → Circuit g →
      Circuit (X := X) (Y := Strings) (fun n x => f n x ++ g n x)
  | loads {q} : Poly q → Circuit (X := fun n => Word (q n)) (Y := Strings)
      (fun _ z => Binary.loads (List.ofFn z))
  | exceptions {f : Arr Word Strings} (N : ℕ) (g : Arr Word Bit) : Circuit f →
      Circuit (X := Word) (Y := Strings) (fun n x => if n < N then [true,!g n x] else f n x)
  | unpack {q} : Poly q → Circuit (X := fun n => Word (q n)) (Y := Pair)
      (fun n z => (readWord n (slice z 0 n),readWord n (slice z n n)))
  | pack {q} : Poly q → Circuit (X := Pair) (Y := fun n => Word (q n)) (fun _ z => readWord _ (bits z))
  | singleton {b} : Poly b → Circuit (X := Strings) (Y := Tasks) (fun n p => [Binary.solo (b n) p])
  | assemble {k b} : Poly k → Poly b →
      Circuit (X := ProdTy Strings (ProdTy Strings (fun n => Fin (k n) → Word (b n)))) (Y := Tasks)
        (fun n z => Binary.bundle n z.1 z.2.1 z.2.2)
  | render {X m} {j : Arr X Tasks} : Circuit j → Poly m →
      (∀ n x, (j n x).length ≤ m n ∧ ∀ t ∈ j n x, Job.ok (m n) t) →
      Circuit (X := X) (Y := Strings) (fun n x => compile (j n x))
  | write {q b} : Poly q → Poly b →
      Circuit (X := ProdTy Strings Strings) (Y := fun n => Word (q n))
        (fun n z => Binary.emit _ (b n) (z.1.take (2*n)) z.2)

/-- There is one concrete binary convention, no compiler parameter. -/
inductive CircuitSAT | padded

def CircuitSAT.V (_ : CircuitSAT) : Arr Pair Bit := fun _ z => Binary.check z.1 z.2
def CircuitSAT.header (_ : CircuitSAT) : Arr Word Strings := fun _ => Binary.header
def CircuitSAT.dummy (_ : CircuitSAT) : Arr (fun _ => Unit) Word := fun _ _ _ => false

theorem CircuitSAT.invalid (C : CircuitSAT) (n) (w : Word n) : C.V n (C.dummy n (),w) = false := by
  cases n with
  | zero => simp [V,Binary.check,bitAt,Expr.read,List.getD]
  | succ n => simp [V,Binary.check,bitAt_of_lt _ _ (Nat.succ_pos n),dummy]

theorem CircuitSAT.read (C : CircuitSAT) : Circuit C.header := .header
theorem CircuitSAT.blank (C : CircuitSAT) : Circuit C.dummy := .blank

abbrev Witness (C : CircuitSAT) {n : ℕ} (x : Word n) := {w : Word n // C.V n (x,w)}
abbrev Answer (C : CircuitSAT) {n : ℕ} (x : Word n) := Option (Witness C x)
abbrev Finder (C : CircuitSAT) := ∀ n, (x : Word n) → Law (Answer C x)
abbrev Sampler := ∀ n, Law (Word n)

/-- Worst-case clocked solver, with its random tape exposed. Checking the answer
is part of the deterministic block. Garbage answers are failures. -/
structure Solver (C : CircuitSAT) where
  b : ℕ → ℕ
  polynomial : Poly b
  run : ∀ n, (x : Word n) → Word (b n) → Answer C x
  clock : ℕ → ℕ
  time : Poly clock
  printer : Generator
  uniform : ∀ n x r,
    let bank := (Stream.run (printer.print n (clock n)) (start (List.ofFn x ++ List.ofFn r))).bank
    (run n x r).map Subtype.val = if head bank then some (readWord n bank.tail) else none

variable {C : CircuitSAT} (F : Solver C)

def Solver.play : Finder C := fun n x => (coinLaw _).map (F.run n x)
def Solver.rate {n} (x : Word n) := success (F.play n x)

def Solver.code (n : ℕ) := F.printer.print n (F.clock n)

theorem Solver.accepts (n) (x : Word n) (r : Word (F.b n)) :
    out (F.code n) (List.ofFn x ++ List.ofFn r) = (F.run n x r).isSome := by
  have h := congrArg Option.isSome (F.uniform n x r)
  unfold out code; simpa [apply_ite Option.isSome] using h.symm

def verified {n} (x : Word n) (w : Word n) : Answer C x :=
  if h : C.V n (x,w) then some ⟨w,h⟩ else none

@[simp] theorem verified_some {n} (x w : Word n) :
    (verified (C := C) x w).isSome = C.V n (x,w) := by unfold verified; split <;> simp_all

def Satisfiable (C : CircuitSAT) {n} (x : Word n) := ∃ w, C.V n (x,w)

def Language := ∀ n, Word n → Prop

/-- A uniform verifier outputs a polynomial-size straight-line Boolean test
on its certificate ports, with the instance already substituted as literals. -/
structure Verifier where
  b : ℕ → ℕ
  limit : ℕ → ℕ
  bits : Poly b
  clock : Poly limit
  program : Arr Word Strings
  uniform : Circuit program
  length : ∀ n x, (program n x).length ≤ limit n

def Verifier.test (T : Verifier) (n : ℕ) (x : Word n) (y : Word (T.b n)) :=
  out (T.program n x) (List.ofFn y)

def NP (P : Language) := ∃ T : Verifier, ∀ n x, P n x ↔ ∃ y, T.test n x y

/-- Rectangular random tapes, one independently checked row per attempt.
This includes every single-tape decision via the constant one row count. -/
def RP (P : Language) := ∃ (T : Verifier) (k : ℕ → ℕ), Poly k ∧ (∀ n, 1 ≤ k n) ∧
  ∀ n x, (P n x → 1/2 ≤ chance (coinLaw (Fin (k n) → Word (T.b n)))
    (fun r => !(decide (∀ i, !(T.test n x (r i)))))) ∧
    (¬ P n x → ∀ y, T.test n x y = false)

theorem rp_np {P : Language} (h : RP P) : NP P := by
  obtain ⟨T,k,_,_,h⟩ := h
  refine ⟨T,fun n x => ⟨fun a => ?_,fun ⟨y,hy⟩ => Classical.byContradiction fun b => ?_⟩⟩
  · by_contra! bad
    have t := (h n x).1 a
    norm_num [chance,bad,ind,Law.const] at t
  · exact Bool.noConfusion (hy.symm.trans ((h n x).2 b y))

theorem read_slice {m n} (x : Word m) (hn : n ≤ m) :
    List.ofFn (readWord n ((List.ofFn x).take n)) = (List.ofFn x).take n := by
  rw [zeroPad (by simp)]
  simp [min_eq_left hn]

theorem read_pad {n m} (x : Word n) (hn : n ≤ m) :
    (List.ofFn (readWord m (List.ofFn x))).take n = List.ofFn x := by
  rw [zeroPad (by simpa using hn),List.take_append_of_le_length (by simp)]
  simp

namespace Verifier
variable (T : Verifier)
def budget (n : ℕ) := T.b n + T.limit n + 1
theorem polynomial : Poly T.budget := (T.bits.add T.clock).add (.const 1)
def jobs : Arr Word Tasks := fun n x => [Binary.solo (T.b n) (T.program n x)]
theorem caps (n : ℕ) (x : Word n) :
    (T.jobs n x).length ≤ T.budget n ∧ ∀ j ∈ T.jobs n x, Job.ok (T.budget n) j := by
  have t := T.length n x
  unfold budget jobs
  refine ⟨by simp,?_⟩
  intro j hj; simp at hj; subst j
  refine ⟨Binary.vars_fit (by simp; omega),Binary.lit_fit _ _,?_,?_⟩
  · simp [Binary.solo,Binary.literals]; omega
  · simp [Binary.solo,Binary.ports]; omega

def instanceBits (a : ℕ) (n) (x : Word n) := Binary.emit (n^a) (T.b n) [] (compile (T.jobs n x))

theorem produces (a) : Circuit (X := Word) (Y := fun n => Word (n^a)) (T.instanceBits a) := by
  have j : Circuit T.jobs := (Circuit.singleton T.bits).comp T.uniform
  unfold instanceBits
  simpa only [List.take_nil] using
    (Circuit.write (.pow .size a) T.bits).comp (.pair .emptyHeader (j.render T.polynomial T.caps))

theorem specializes (E : Capacity T.budget) (n) (hn : E.start ≤ n) (x : Word n) (C : CircuitSAT) :
    (∃ y, T.test n x y) ↔ Satisfiable C (T.instanceBits E.a n x) := by
  obtain ⟨h2,hc⟩ := E.room n hn
  have len := compile_length (T.caps n x).1 (T.caps n x).2
  have small : T.b n ≤ Binary.slots (n^E.a) := by unfold budget at hc; omega
  have room : T.b n ≤ n^E.a := by unfold Binary.slots at small; omega
  have test_eq (z : Word (n^E.a)) :
      C.V _ (T.instanceBits E.a n x,z) = true ↔
      readWord _ ((List.ofFn z).take (T.b n)) = z ∧ out (T.program n x) ((List.ofFn z).take (T.b n)) = true := by
    have eq : slice z 0 (T.b n) = (List.ofFn z).take (T.b n) := by
      apply List.ext_getElem (by simp [slice,min_eq_left room])
      intro i hi _; have e : i < n^E.a := by simp [slice] at hi; omega
      rw [slice_get,zero_add,bitAt_of_lt _ _ e]; simp
    have spec := Binary.emitted (show 0 < n^E.a from pow_pos (by omega) _)
      small [] (T.jobs n x) (T.caps n x).2 (len.trans (by omega)) z
    simpa [CircuitSAT.V,instanceBits,jobs,Binary.solo,Job.test,Binary.var_values,eq] using spec
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨_,(test_eq (readWord _ (List.ofFn y))).mpr (by rw [read_pad y room]; exact ⟨rfl,hy⟩)⟩
  · rintro ⟨w,hw⟩
    refine ⟨readWord _ ((List.ofFn w).take (T.b n)),?_⟩
    rw [test,read_slice w room]
    exact ((test_eq w).mp hw).2
end Verifier

abbrev Table (F : Solver C) (k n : ℕ) := Fin k → Word (F.b n)

def misses {n k} (x : Word n) (r : Table F k n) :=
  decide (∀ i, !(F.run n x (r i)).isSome)

theorem Solver.missProb {n} (x : Word n) (k : ℕ) :
    chance (coinLaw (Table F k n)) (misses F x) = (1-F.rate x)^k := by
  have h := chance_all (fun r => !(F.run n x r).isSome) k
  simp only [chance,ind_not,Law.compl] at h
  exact h

def Solver.decision (T : Verifier) (a d : ℕ) (short : Arr Word Bit) : Verifier where
  b n := F.b (n^a)
  limit n := 2 + 2*n^a + F.clock (n^a)
  bits := F.polynomial.comp (.pow .size a)
  clock := ((Poly.const 2).add ((Poly.const 2).mul (.pow .size a))).add (F.time.comp (.pow .size a))
  program n x := if n < d then [true,!short n x]
    else Binary.loads (List.ofFn (T.instanceBits a n x)) ++ F.code (n^a)
  uniform := Circuit.exceptions d short
    (((Circuit.loads (.pow .size a)).comp (T.produces a)).concat
      ((Circuit.print (X := Word) F.printer F.time).shift (.pow .size a) |>.comp
        (T.produces a)))
  length n x := by
    have l (z : Prefix) : (Binary.loads z).length = 2*z.length := by
      unfold Binary.loads; generalize he : z.reverse = y
      rw [← List.length_reverse (as := z),he]
      clear he
      induction y with
      | nil => rfl
      | cons b y ih => simp [ih]; omega
    have h : (F.code (n^a)).length ≤ F.clock (n^a) := F.printer.length _ _
    split <;> simp [l] <;> omega

def Easy (c : ℕ) := ∃ N : ℕ, ∀ n, N ≤ n → ∀ x : Word n, Satisfiable C x →
  1/100 < tapes c n * F.rate x

theorem Solver.amp {c n} (x : Word n)
    (h : 1/100 < tapes c n * F.rate x) :
    1/2 ≤ chance (coinLaw (Table F (100*tapes c n) n)) (fun r => !misses F x r) := by
  let k := 100*tapes c n
  have h0 : 0 ≤ F.rate x := chance0 _ _
  have h1 : F.rate x ≤ 1 := chance1 _ _
  have lb : 1 ≤ k * F.rate x := by unfold k; push_cast; linarith
  have step : (1-F.rate x)^(k+1) = (1-F.rate x)^k*(1-F.rate x) := pow_succ _ _
  have t := retry_tail h0 h1 k
  have h' := F.missProb x k
  unfold chance at *
  simp only [ind_not,Law.compl]
  rw [h']
  linarith only [t,step,mul_le_mul_of_nonneg_right lb (pow_nonneg (sub_nonneg.mpr h1) k)]

/-- Reduce an arbitrary existential circuit to a padded SAT instance, then use
100 k independent verified trials. A fixed finite truth table covers the cutoff. -/
theorem collapse {c} (he : Easy F c) : NP = RP := by
  classical
  obtain ⟨N,hN⟩ := he
  funext P; apply propext
  refine ⟨?_,rp_np⟩
  rintro ⟨T,sem⟩
  obtain ⟨E⟩ := T.polynomial.capacity
  let q := fun n : ℕ => n^E.a
  let d := N + E.start
  let dec : Arr Word Bit := fun n x => decide (P n x)
  let U := F.decision T E.a d dec
  let K := fun n => 100*tapes c (q n)+1
  have pq : Poly q := Poly.size.pow _
  have pk : Poly K := ((Poly.const 100).mul ((Poly.tape c).comp pq)).add (.const 1)
  refine ⟨U,K,pk,fun _ => Nat.succ_pos _,fun n x => ?_⟩
  by_cases hn : n < d
  · have s (y) : U.test n x y = decide (P n x) := by
      simp only [U,Verifier.test,Solver.decision,hn,ite_true,dec]
      cases decide (P n x) <;> rfl
    constructor
    · intro h; norm_num [chance,s,h,K,ind,Law.const]
    · intro h; simp [s,h]
  have hs : E.start ≤ n := by unfold d at hn; omega
  have hq : N ≤ q n := by
    have hh := Nat.le_self_pow (show E.a ≠ 0 by have := E.ha; omega) n
    unfold q; unfold d at hn; omega
  let u := T.instanceBits E.a n x
  have eq : P n x ↔ Satisfiable C u := (sem n x).trans (T.specializes E n hs x C)
  have s (y) : U.test n x y = (F.run (q n) u y).isSome := by
    simp only [U,Verifier.test,Solver.decision,hn,ite_false,Binary.loads_run]
    exact F.accepts _ _ _
  constructor
  · intro h
    simp only [s]
    have a := F.amp u (hN _ hq u (eq.mp h))
    change _ ≤ chance (coinLaw (Table F (K n) (q n))) (fun r => !(misses F u r))
    have h1 := F.missProb u (K n)
    have h2 := F.missProb u (100*tapes c (q n))
    unfold chance at *
    simp only [ind_not,Law.compl] at a ⊢
    rw [h1]; rw [h2] at a
    have m : 0 ≤ F.rate u := chance0 _ _
    have p : F.rate u ≤ 1 := chance1 _ _
    unfold K; rw [pow_succ]
    linarith only [a,mul_nonneg (pow_nonneg (sub_nonneg.mpr p) (100*tapes c (q n))) m]
  · intro h y; rw [s]
    cases F.run (q n) u y with
    | none => rfl
    | some w => exact (h (eq.mpr ⟨w.val,w.property⟩)).elim

#print axioms Uniform.execution
#print axioms Verifier.specializes
#print axioms collapse
end Public
