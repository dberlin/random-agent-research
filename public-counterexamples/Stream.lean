module
public import Clocks
@[expose] public section
namespace Public.Stream
abbrev Bits := List Bool

/-- Straight-line wiring. The read cursor can move down the wire bank, latch
one operand and rewind, or push a new NAND and rewind. -/
structure State where
  bank : Bits
  cursor : Bits
  latch : Bool

def head (x : Bits) := x.head?.getD false

def start (x : Bits) : State := ⟨x,x,false⟩

def tick (a b : Bool) (s : State) : State :=
  if a then
    let v := if b then false else !(s.latch && head s.cursor)
    start (v :: s.bank)
  else if b then ⟨s.bank,s.bank,head s.cursor⟩
  else ⟨s.bank,s.cursor.tail,s.latch⟩

def run : Bits → State → State
  | a::b::p, s => run p (tick a b s)
  | _, s => s

def skip (i : ℕ) := List.replicate (2*i) false

def nand (i j : ℕ) := skip i ++ [false,true] ++ skip j ++ [true,false]

theorem run_skip (i) (p : Bits) (s : State) :
    run (skip i ++ p) s = run p ⟨s.bank,s.cursor.drop i,s.latch⟩ := by
  induction i generalizing s with
  | zero => simp [skip]
  | succ i ih =>
    rw [show skip (i+1) = false :: false :: skip i by
      simp [skip,mul_add,List.replicate_succ],List.cons_append,List.cons_append,run,ih]
    simp [tick]

theorem run_nand (i j) (p x : Bits) :
    run (nand i j ++ p) (start x) =
      run p (start ((!(x.getD i false && x.getD j false)) :: x)) := by
  simp only [nand,List.append_assoc,run_skip,List.cons_append,List.nil_append,run,tick,start,head]
  simp [List.head?_drop,List.getD]

/-- Formulas at a single layer; inputs name wires of the preceding bank. -/
inductive Expr where
  | var (i : ℕ)
  | zero
  | gate (x y : Expr)

namespace Expr
def neg (x : Expr) := gate x x
def conj (x y : Expr) := neg (gate x y)
def disj (x y : Expr) := gate (neg x) (neg y)
def mux (b x y : Expr) := disj (conj b x) (conj (neg b) y)
def lit (b : Bool) := if b then neg zero else zero

def eval (v : ℕ → Bool) : Expr → Bool
  | var i => v i
  | zero => false
  | gate x y => !(eval v x && eval v y)

@[simp] theorem eval_neg (v) (x) : eval v (neg x) = !eval v x := by simp [neg,eval]
@[simp] theorem eval_conj (v) (x y) : eval v (conj x y) = (eval v x && eval v y) := by simp [conj,eval]
@[simp] theorem eval_disj (v) (x y) : eval v (disj x y) = (eval v x || eval v y) := by simp [disj,eval]
@[simp] theorem eval_mux (v) (b x y) :
    eval v (mux b x y) = if eval v b then eval v x else eval v y := by
  cases h : eval v b <;> simp [mux,h]
@[simp] theorem eval_lit (v) (b) : eval v (lit b) = b := by cases b <;> simp [lit,eval]

def size : Expr → ℕ
  | var _ => 2
  | zero => 1
  | gate x y => y.size + x.size + 1

def maxRef : Expr → ℕ
  | var i => i
  | zero => 0
  | gate x y => max x.maxRef y.maxRef

def gen (k : ℕ) : Expr → Bits
  | var i => nand (k+i) (k+i) ++ nand 0 0
  | zero => [true,true]
  | gate x y => y.gen k ++ x.gen (k+y.size) ++ nand 0 x.size

def read (x : Bits) (i : ℕ) := x.getD i false

theorem gen_ok (x : Bits) (p : Bits) (e : Expr) (t : Bits) :
    ∃ y : Bits, y.length = e.size ∧ head y = e.eval (read x) ∧
    run (e.gen t.length ++ p) (start (t ++ x)) = run p (start (y ++ t ++ x)) := by
  induction e generalizing p t with
  | zero => exact ⟨[false],rfl,rfl,rfl⟩
  | var i =>
    refine ⟨[read x i, !read x i],rfl,rfl,?_⟩
    simp [gen,run_nand,List.getD,List.getElem?_append_right,read]
  | gate a b ha hb =>
    obtain ⟨y,ly,ey,hb'⟩ := hb (a.gen (t.length+b.size) ++ nand 0 a.size ++ p) t
    obtain ⟨z,lz,ez,ha'⟩ := ha (nand 0 a.size ++ p) (y ++ t)
    refine ⟨(gate a b).eval (read x) :: (z ++ y),?_,?_,?_⟩
    · simp [size,lz,ly,add_comm]
    · rfl
    · simp only [gen,List.append_assoc] at *
      rw [hb']
      rw [List.length_append,ly,add_comm b.size] at ha'
      rw [ha',run_nand]
      have zy : z ≠ [] := by
        intro e; rw [e] at lz; cases a <;> simp [size] at lz
      have yy : y ≠ [] := by
        intro e; rw [e] at ly; cases b <;> simp [size] at ly
      have h1 : (z ++ (y ++ (t ++ x))).getD 0 false = a.eval (read x) := by
        rw [← ez]; cases z <;> simp_all [head,List.getD]
      have h2 : (z ++ (y ++ (t ++ x))).getD a.size false = b.eval (read x) := by
        rw [← ey,← lz]; cases y <;> simp_all [head,List.getD]
      simp only [h1,h2,List.cons_append,List.append_assoc,eval]

theorem length_gen (k : ℕ) (e : Expr) :
    (e.gen k).length ≤ e.size * (4*(k+e.maxRef+e.size)+4) := by
  induction e generalizing k with
  | zero => simp [gen,size,maxRef]
  | var i => simp [gen,size,maxRef,nand,skip]; omega
  | gate a b ha hb =>
    simp only [gen,List.length_append,size,maxRef]
    let u := 4*(k+max a.maxRef b.maxRef+(b.size+a.size+1))+4
    have x := (ha (k+b.size)).trans (Nat.mul_le_mul_left _ (show _ ≤ u by unfold u; omega))
    have y := (hb k).trans (Nat.mul_le_mul_left _ (show _ ≤ u by unfold u; omega))
    have z : (nand 0 a.size).length ≤ u := by simp [nand,skip,u]; omega
    change _ ≤ _ * u
    rw [add_mul,add_mul,one_mul]; omega

def zeros (k : ℕ) := List.replicate (2*k) true

theorem run_zeros (k : ℕ) (p x : Bits) :
    run (zeros k ++ p) (start x) = run p (start (List.replicate k false ++ x)) := by
  induction k generalizing x with
  | zero => simp [zeros]
  | succ k ih =>
    rw [show zeros (k+1) = true :: true :: zeros k by
      simp [zeros,mul_add,List.replicate_succ],List.cons_append,List.cons_append,run]
    change run (zeros k ++ p) (start (false :: x)) = _
    rw [ih,show List.replicate (k+1) false = List.replicate k false ++ [false] by
      rw [List.replicate_add]; rfl,List.append_assoc]; rfl

def stride (e : Expr) (B k : ℕ) : Bits := zeros (B-e.size) ++ e.gen (B-e.size+k)

theorem stride_ok (x : Bits) (p : Bits) (e : Expr) (t : Bits) (B : ℕ) (h : e.size ≤ B) :
    ∃ y : Bits, y.length = B ∧ head y = e.eval (read x) ∧
    run (e.stride B t.length ++ p) (start (t ++ x)) = run p (start (y ++ t ++ x)) := by
  let r := List.replicate (B-e.size) false
  obtain ⟨y,ly,ey,he⟩ := gen_ok x p e (r ++ t)
  have hy : y ≠ [] := by intro hy; rw [hy] at ly; cases e <;> simp [size] at ly
  refine ⟨y ++ r,by simp [ly,r]; omega,by cases y <;> simp_all [head],?_⟩
  rw [stride,List.append_assoc,run_zeros]
  simp only [r,List.length_append,List.length_replicate,List.append_assoc] at he ⊢
  exact he

def layer (B : ℕ) (f : ℕ → Expr) : ℕ → Bits
  | 0 => []
  | k+1 => layer B f k ++ (f k).stride B (k*B)

def addr (B n i : ℕ) := (n-1-i)*B

theorem layer_ok (x p : Bits) (B n : ℕ) (f : ℕ → Expr) (h : ∀ i, i < n → (f i).size ≤ B) :
    ∃ t : Bits, t.length = n*B ∧ run (layer B f n ++ p) (start x) = run p (start (t ++ x)) ∧
    ∀ i, i < n → read (t ++ x) (addr B n i) = eval (read x) (f i) := by
  induction n generalizing p with
  | zero => exact ⟨[], by simp,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨t,lt,ht,vt⟩ := ih ((f n).stride B (n*B) ++ p) (fun i hi => h i (by omega))
    obtain ⟨y,ly,ey,hy⟩ := stride_ok x p (f n) t B (h n (by omega))
    rw [lt] at hy
    refine ⟨y ++ t,by simp [ly,lt,add_mul,add_comm],?_,?_⟩
    · rw [layer,List.append_assoc,ht,hy]
    · intro i hi
      by_cases eq : i = n
      · subst i
        have yn : y ≠ [] := by
          intro e; have := h n (by omega); rw [e] at ly; cases he : f n <;> simp [he,size] at this <;> simp at ly <;> omega
        cases y <;> simp_all [addr,read,List.getD,head]
      · have ha : addr B (n+1) i = y.length + addr B n i := by
          unfold addr; rw [ly,show n+1-1-i = 1+(n-1-i) by omega,add_mul,one_mul]
        rw [ha,List.append_assoc]
        simpa [read,List.getD,List.getElem?_append_right] using vt i (by omega)

theorem layer_length (B n m : ℕ) (f : ℕ → Expr)
    (h : ∀ i, i < n → (f i).size ≤ B ∧ (f i).maxRef ≤ m) :
    (layer B f n).length ≤ n * (2*B + B * (4*(B+n*B+m+B)+4)) := by
  induction n with
  | zero => simp [layer]
  | succ n ih =>
    have e := h n (by omega)
    have g := (f n).length_gen (B-(f n).size+n*B)
    rw [layer,List.length_append,Nat.succ_mul]
    apply Nat.add_le_add
    · exact (ih (fun i hi => h i (by omega))).trans (by gcongr; omega)
    · rw [stride,List.length_append,zeros,List.length_replicate]
      apply Nat.add_le_add (by omega)
      exact g.trans (Nat.mul_le_mul e.1 (by rw [Nat.add_mul n 1 B,one_mul]; omega))

end Expr
end Public.Stream
