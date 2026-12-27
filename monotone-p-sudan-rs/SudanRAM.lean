module
public import SudanDecide

@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace Sudan.RAM
open Binary RR Solve Machine

/-! First-order, finite syntax. No semantic functions, arbitrary families of
constants, running times or advice are stored in a program. The larger
operations are implemented by the actual elimination and series recursions.
All arithmetic expressions have fixed depth. -/

inductive SetCode
  | input | full | diff (s t : SetCode)

inductive Num
  | imm (a : ℕ) | len | field | bits | card (s : SetCode)
  | mul (a b : Num) | div (a b : Num) | root (a : Num)

inductive Entries
  | one | x | y | add (a b : Entries) | mul (a b : Entries)
  | powX (a : Entries) | powY (a : Entries)

structure MatrixCode where
  rows : SetCode
  height : Num
  weight : Num
  entry : Entries

inductive PolyCode
  | kernel (matrix : MatrixCode)
  | zero | varX | varY
  | add (a b : PolyCode)

inductive ListCode
  | series (f : PolyCode) (depth : Num)
  | single (a : Num)
  | join (a b : ListCode)

inductive Test
  | atAll (s : SetCode)
  | atSome (s : SetCode)
  | neg (t : Test) | and (t u : Test)

inductive Program
  | halt (b : Bool)
  | lt (a b : Num) (t f : Program)
  | some (l : ListCode) (t : Test)

variable {N : ℕ} (hn : 4 ≤ N) (x : Input N)

def SetCode.run (hn : 4 ≤ N) (x : Input N) : SetCode → Finset (Grid (F N))
  | .input => readGrid hn x
  | .full => univ
  | .diff s t => s.run hn x \ t.run hn x

def Num.run (hn : 4 ≤ N) (x : Input N) : Num → ℕ
  | .imm a => a
  | .len => N
  | .field => order N
  | .bits => Sudan.bits N
  | .card s => (s.run hn x).card
  | .mul a b => a.run hn x * b.run hn x
  | .div a b => a.run hn x / b.run hn x
  | .root a => (a.run hn x).sqrt

/-- A structural exponent bounds all integer subexpressions, not just the
final value. Even unary registers of this width suffice. -/
def Num.space : Num → ℕ
  | .imm a => a+1
  | .len | .field | .bits | .card _ => 1
  | .mul a b | .div a b => a.space+b.space
  | .root a => a.space

theorem num_bound (n : Num) : n.run hn x ≤ (N+1)^n.space := by
  have q2 := (dimension (N := N) (by omega)).1
  have q : order N ≤ N := by nlinarith
  induction n with
  | imm a =>
    rw [Num.space,Num.run]
    exact (show a < 2^a from Nat.lt_two_pow_self).le.trans
      ((Nat.pow_le_pow_left (by omega : 2 ≤ N+1) a).trans (Nat.pow_le_pow_right (by omega) (by omega)))
  | len => simp [Num.run,Num.space]
  | field => simp only [Num.run,Num.space,pow_one]; omega
  | bits => simp only [Num.run,Num.space,pow_one]; exact (Nat.log_le_self _ _).trans (Nat.le_succ _)
  | card s =>
    rw [Num.run,Num.space,pow_one]
    exact (card_le_univ _).trans (by simpa [Grid,Binary.size hn,← sq] using q2.trans (Nat.le_succ N))
  | mul a b ha hb => rw [Num.space,Num.run,pow_add]; exact Nat.mul_le_mul ha hb
  | div a b ha _ =>
    rw [Num.space,Num.run]
    exact (Nat.div_le_self _ _).trans (ha.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  | root a ha => rw [Num.space,Num.run]; exact (Nat.sqrt_le_self _).trans ha

def Entries.run {K : Type} [Field K] (p : Grid K) (i : Col) : Entries → K
  | .one => 1
  | .x => p.1
  | .y => p.2
  | .add a b => a.run p i + b.run p i
  | .mul a b => a.run p i * b.run p i
  | .powX a => a.run p i ^ i.2
  | .powY a => a.run p i ^ i.1

def MatrixCode.columns (M : MatrixCode) := cols (M.height.run hn x) (M.weight.run hn x)

def MatrixCode.table (M : MatrixCode) :=
  let e := ((indexQ hn).prodCongr (indexQ hn)).trans finProdFinEquiv
  (((M.rows.run hn x).image e).sort (· ≤ ·)).map fun j i => M.entry.run (e.symm j) i

attribute [local instance] Solve.colOrder

def MatrixCode.build (M : MatrixCode) :=
  Solve.build (M.columns hn x) (Eliminate.solve (M.columns hn x) (M.table hn x))

def PolyCode.run (hn : 4 ≤ N) (x : Input N) : PolyCode → Bi (F N)
  | .kernel M => M.build hn x
  | .zero => 0
  | .varX => C X
  | .varY => X
  | .add a b => a.run hn x + b.run hn x

def ListCode.run (hn : 4 ≤ N) (x : Input N) : ListCode → Finset (F N)[X]
  | .series f d => candidates (f.run hn x) (d.run hn x)
  | .single a => {X^(a.run hn x)}
  | .join a b => a.run hn x ∪ b.run hn x

def Test.run (hn : 4 ≤ N) (x : Input N) (P : (F N)[X]) : Test → Prop
  | .atAll s => graph P ⊆ s.run hn x
  | .atSome s => ∃ i ∈ graph P, i ∈ s.run hn x
  | .neg t => ¬t.run hn x P
  | .and t u => t.run hn x P ∧ u.run hn x P

def Program.run (hn : 4 ≤ N) (x : Input N) : Program → Bool
  | .halt b => b
  | .lt a b t f => if a.run hn x < b.run hn x then t.run hn x else f.run hn x
  | .some l t => decide (∃ P ∈ l.run hn x, t.run hn x P)

/-- Safety bounds the data-dependent DFS, its live degrees, and its output.
All other loops have polynomial bounds by syntactic depth, num_bound, and
one-row recursion of Eliminate.solve. -/
def ListCode.Safe (hn : 4 ≤ N) (x : Input N) (z : ℕ) : ListCode → Prop
  | .series f d =>
    let R := f.run hn x
    let r := d.run hn x
    nodes R r ≤ z ∧ (candidates R r).card ≤ z ∧
      (∀ i T, i ≤ r → Reached R i T → Box T z z) ∧
      ∀ P ∈ candidates R r, P.natDegree ≤ z
  | .single _ => True
  | .join a b => a.Safe hn x z ∧ b.Safe hn x z

def Program.Safe (hn : 4 ≤ N) (x : Input N) (z : ℕ) : Program → Prop
  | .halt _ => True
  | .lt a b t f => if a.run hn x < b.run hn x then t.Safe hn x z else f.Safe hn x z
  | .some l _ => l.Safe hn x z

def ellCode (c : ℕ) := Num.root (.div .field (.mul (.imm (384*c)) .bits))
def degreeCode (c : ℕ) := Num.mul (.imm 2) (ellCode c)
def limitCode (c : ℕ) := Num.div (.mul .field .field) (.mul (.imm 3) (degreeCode c))

def code (c : ℕ) : Program :=
  let matrix : MatrixCode := ⟨.input,.field,degreeCode c,.mul (.powX .x) (.powY .y)⟩
  .lt (.imm 0) (ellCode c)
    (.lt (degreeCode c) .field
      (.lt (limitCode c) (.card .input) (.halt true)
        (.some (.series (.kernel matrix) (degreeCode c)) (.atAll .input)))
      (.halt false)) (.halt false)

theorem semantics (c : ℕ) : (code c).run hn x = (Machine.run c x).bit := by
  have ell : (ellCode c).run hn x = width c N := rfl
  have deg : (degreeCode c).run hn x = 2*width c N := rfl
  have lim : (limitCode c).run hn x = cutoff (order N) (2*width c N) := by
    rw [limitCode,Num.run,Num.run,Num.run,Num.run,Num.run,deg,cutoff,sq]
  simp only [code,Program.run,ell,deg,lim,Num.run,SetCode.run]
  rw [Machine.run]
  by_cases h : Active c N
  · rw [dite_eq_left h,ite_eq_left (show 0 < width c N from h.2.1),ite_eq_left h.2.2]
    dsimp only
    split
    · rfl
    · apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq,decide_eq_true_eq]
      rfl
  · rw [dite_eq_right h]
    by_cases e : 0 < width c N
    · rw [ite_eq_left e,ite_eq_right (show ¬ 2*width c N < order N from fun g => h ⟨hn,e,g⟩)]
      rfl
    · rw [ite_eq_right e]; rfl

theorem bounded (c : ℕ) : (code c).Safe hn x (2*(N+1)) := by
  let Q := order N
  let d := 2*width c N
  let S := readGrid hn x
  let R := interpolate (indexQ hn) d S
  have qsq : Q*Q = Q^2 := (sq Q).symm
  simp only [code,Program.Safe,Num.run,degreeCode,ellCode,limitCode,SetCode.run,ListCode.Safe]
  change if 0 < width c N then (if d < Q then (if Q*Q / (3*d) < S.card then True else
    nodes R d ≤ 2*(N+1) ∧ (candidates R d).card ≤ 2*(N+1) ∧
      (∀ i T, i ≤ d → Reached R i T → Box T (2*(N+1)) (2*(N+1))) ∧
      ∀ P ∈ candidates R d, P.natDegree ≤ 2*(N+1)) else True) else True
  rw [qsq]
  split
  next he =>
    split
    next hd =>
      split
      · trivial
      next hs =>
        have dp : 1 ≤ d := by unfold d; omega
        have qp : 1 ≤ Q := by omega
        have q2 : Q^2 ≤ N := (dimension (by omega)).1
        have qn : Q ≤ N := by nlinarith
        have tm : d*height Q d ≤ Q-1 := by rw [mul_comm]; exact Nat.div_mul_le_self _ _
        have ht : height Q d ≤ Q := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
        obtain ⟨nz,y,b,_⟩ := interpolated (indexQ hn) dp (show S.card ≤ cutoff Q d from not_lt.mp hs)
        have a : (headPoly R).natDegree ≤ height Q d := (head_height R).trans y
        refine ⟨(nodes_bound nz d).trans ((Nat.add_le_add (Nat.le_refl 1)
          ((Nat.mul_le_mul_left d a).trans tm)).trans (by omega)),
          (candidates_bound nz d).trans (a.trans (by omega)),?_,?_⟩
        · intro i T le r
          have v := all_boxes qp le (show Box R (Q-1) (height Q d) from ⟨y,b⟩) r
          exact ⟨v.1.trans (by omega),fun j => (v.2 j).trans (by omega)⟩
        · exact fun _ p => (candidate_degree p).trans (by omega)
    next => trivial
  next => trivial

end Sudan.RAM
