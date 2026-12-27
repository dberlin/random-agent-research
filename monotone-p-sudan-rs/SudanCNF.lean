module
public import SudanInput
public import Mathlib.Data.List.OfFn

@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace Sudan.CP

abbrev Wire (N n : ℕ) := Fin N ⊕ Fin n

def prior {N n : ℕ} (i : Fin n) : Wire N n → Prop
  | .inl _ => True
  | .inr j => j < i

/-- Arbitrary Boolean fan-in-two gates; constants and negations can ignore
one or both inputs. Indices give a topological order. -/
structure Dag (N : ℕ) where
  size : ℕ
  lhs : Fin size → Wire N size
  rhs : Fin size → Wire N size
  op : Fin size → Bool → Bool → Bool
  ordered : ∀ i, prior i (lhs i) ∧ prior i (rhs i)
  out : Wire N size

variable {N n : ℕ} {A : Type}

abbrev Lit (A : Type) := A × Bool
abbrev Clause (A : Type) := List (Lit A)
abbrev CNF (A : Type) := List (Clause A)

def Holds (u : A → Bool) (D : Clause A) := ∃ l ∈ D, u l.1 = l.2
def Sat (u : A → Bool) (D : CNF A) := ∀ c ∈ D, Holds u c

def Short (D : CNF A) := ∀ c ∈ D, c.length ≤ 3

/-- Split formulas use separate copies of A for private wire variables.
A shared literal on side b must have sign b. -/
structure Split (N : ℕ) (A : Type) where
  clauses : Bool → CNF (Fin N ⊕ A)
  short : ∀ b, Short (clauses b)
  polarity : ∀ b, ∀ c ∈ clauses b, ∀ i s, (Sum.inl i,s) ∈ c → s = b

def bit (x : Input N) (i : Fin N) := decide (i ∈ x)

def Side (D : Split N A) (b : Bool) (x : Input N) :=
  ∃ u : A → Bool, Sat (Sum.elim (bit x) u) (D.clauses b)

def Unsat (D : Split N A) := ∀ x, ¬(Side D true x ∧ Side D false x)

def size (D : Split N A) := 3*((D.clauses true).length + (D.clauses false).length)

namespace Dag
variable (G : Dag N)

def Valid (u : Wire N G.size → Bool) :=
  ∀ i, u (.inr i) = G.op i (u (G.lhs i)) (u (G.rhs i))

def bitsOf (u : Wire N n → Bool) : Input N := univ.filter fun i => u (.inl i) = true

def Computes (P : Input N → Prop) : Prop :=
  (∀ x, ∃ u, G.Valid u ∧ bitsOf u = x) ∧ ∀ u, G.Valid u → (u G.out = true ↔ P (bitsOf u))

/-- One ternary clause for each pair of input values. Reusing the same
wire twice is allowed; inconsistent pairs just give tautologies. -/
def gate (i : Fin G.size) (a b : Bool) : Clause (Fin N ⊕ Wire N G.size) :=
  [(.inr (G.lhs i),!a),(.inr (G.rhs i),!b),(.inr (.inr i),G.op i a b)]

def gates := (List.ofFn fun i : Fin G.size =>
  [G.gate i false false,G.gate i false true,G.gate i true false,G.gate i true true]).flatten

theorem gate_mem (c) : c ∈ G.gates ↔ ∃ i a b, c = G.gate i a b := by
  simp only [gates,List.mem_flatten,List.mem_ofFn]
  constructor
  · rintro ⟨l,⟨i,rfl⟩,h⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with h|h|h|h
    · exact ⟨i,false,false,h⟩
    · exact ⟨i,false,true,h⟩
    · exact ⟨i,true,false,h⟩
    · exact ⟨i,true,true,h⟩
  · rintro ⟨i,a,b,rfl⟩
    refine ⟨_,⟨i,rfl⟩,?_⟩
    cases a <;> cases b <;> simp

theorem holds_gate (x : Input N) (u : Wire N G.size → Bool) (i a b) :
    Holds (Sum.elim (bit x) u) (G.gate i a b) ↔
      (u (G.lhs i) = a → u (G.rhs i) = b → u (.inr i) = G.op i a b) := by
  simp [Holds,gate]
  cases a <;> cases b <;> cases u (G.lhs i) <;> cases u (G.rhs i) <;> simp

theorem gates_iff (x : Input N) (u : Wire N G.size → Bool) :
    Sat (Sum.elim (bit x) u) G.gates ↔ G.Valid u := by
  constructor
  · intro h i
    exact (G.holds_gate x u i _ _).mp (h _ ((G.gate_mem _).mpr ⟨i,_,_,rfl⟩)) rfl rfl
  · intro h c hc
    obtain ⟨i,a,b,rfl⟩ := (G.gate_mem c).mp hc
    exact (G.holds_gate x u i a b).mpr (by rintro rfl rfl; exact h i)

def bridge (b : Bool) (i : Fin N) : Clause (Fin N ⊕ Wire N n) :=
  [(.inl i,b),(.inr (.inl i),!b)]

def clauses (b : Bool) : CNF (Fin N ⊕ Wire N G.size) :=
  [(.inr G.out,b)] :: (G.gates ++ List.ofFn (bridge b))

theorem clauses_mem (b : Bool) (c) : c ∈ G.clauses b ↔ c = [(.inr G.out,b)] ∨
    (∃ i a d, c = G.gate i a d) ∨ ∃ i, bridge b i = c := by
  simp only [clauses,List.mem_cons,List.mem_append,gate_mem,List.mem_ofFn]

def formula : Split N (Wire N G.size) where
  clauses := G.clauses
  short b c hc := by
    rcases (G.clauses_mem b c).mp hc with rfl|⟨i,a,d,rfl⟩|⟨i,rfl⟩ <;> simp [gate,bridge]
  polarity b c hc i s m := by
    rcases (G.clauses_mem b c).mp hc with rfl|⟨j,a,d,rfl⟩|⟨j,rfl⟩ <;> simp [gate,bridge] at m
    exact m.2

theorem size_eq : CP.size G.formula = 6*(1+4*G.size+N) := by
  have s : G.gates.length = 4*G.size := by
    rw [gates,List.length_flatten]
    rw [List.map_ofFn]
    change (List.ofFn (fun _ : Fin G.size => 4)).sum = _
    simp [List.ofFn_const,mul_comm]
  simp [CP.size,formula,clauses,s]; ring

theorem bridge_iff (x : Input N) (u : Wire N n → Bool) (b : Bool) :
    (∀ i, Holds (Sum.elim (bit x) u) (bridge b i)) ↔
      if b then bitsOf u ⊆ x else x ⊆ bitsOf u := by
  cases b <;> simp [Holds,bridge,bit,bitsOf,Finset.subset_iff]
  · exact forall_congr' fun i => by cases u (.inl i) <;> simp
  · exact forall_congr' fun i => by cases u (.inl i) <;> simp

theorem side_iff (x : Input N) (b : Bool) :
    Side G.formula b x ↔ ∃ u, G.Valid u ∧ u G.out = b ∧
      (if b then bitsOf u ⊆ x else x ⊆ bitsOf u) := by
  apply exists_congr
  intro u
  rw [← G.gates_iff x,← bridge_iff x u b]
  simp only [Sat,formula,clauses,List.mem_cons,List.mem_append,List.mem_ofFn]
  constructor
  · intro h
    exact ⟨fun c hc => h c (.inr (.inl hc)),by simpa [Holds] using h _ (.inl rfl),
      fun i => h _ (.inr (.inr ⟨i,rfl⟩))⟩
  · rintro ⟨g,e,l⟩ c (rfl|h|⟨i,rfl⟩)
    · simpa [Holds] using e
    · exact g c h
    · exact l i

theorem sides {P : Input N → Prop} (c : G.Computes P) (m : Monotone P) (x : Input N) :
    (Side G.formula true x ↔ P x) ∧ (Side G.formula false x ↔ ¬P x) := by
  obtain ⟨u,hu,eq⟩ := c.1 x
  rw [G.side_iff,G.side_iff]
  simp only [↓reduceIte,Bool.false_eq_true]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨v,hv,o,s⟩; exact m s ((c.2 v hv).mp o)
  · intro h; exact ⟨u,hu,(c.2 u hu).mpr (eq.symm ▸ h),eq.le⟩
  · rintro ⟨v,hv,o,s⟩ h
    have := (c.2 v hv).mpr (m s h)
    simp [o] at this
  · intro h
    exact ⟨u,hu,Bool.eq_false_iff.mpr (fun t => h (eq ▸ (c.2 u hu).mp t)),eq.ge⟩

theorem unsat {P : Input N → Prop} (c : G.Computes P) (m : Monotone P) : Unsat G.formula := by
  intro x h
  exact ((G.sides c m x).2.mp h.2) ((G.sides c m x).1.mp h.1)
end Dag

/-- Each side gets its own block of private variables. -/
abbrev Var (N : ℕ) (A : Type) := Fin N ⊕ (Bool × A)
structure Line (α : Type) where
  coeff : α → ℤ
  rhs : ℤ

/-- Pseudo-Boolean inequality for a clause, including repeated literals. -/
def clauseLine [DecidableEq A] (b : Bool) (c : Clause (Fin N ⊕ A)) : Line (Var N A) :=
  let v (l : Lit (Fin N ⊕ A)) := Sum.map id (fun a => (b,a)) l.1
  ⟨fun i => (c.map fun l => if v l = i then (if l.2 then (1:ℤ) else -1) else 0).sum,
    1 - ((c.filter fun l => !l.2).length : ℤ)⟩

/-- CP lines use ≥. The division rule rounds the right-hand side upward. -/
inductive Rule [DecidableEq A] (D : Split N A) (T : Set (Line (Var N A))) : Line (Var N A) → Prop
  | input (b c) : c ∈ D.clauses b → Rule D T (clauseLine b c)
  | lower (v) : Rule D T ⟨fun i => if i = v then 1 else 0,0⟩
  | upper (v) : Rule D T ⟨fun i => if i = v then -1 else 0,-1⟩
  | combine {l r} : l ∈ T → r ∈ T → (a b : ℕ) →
      Rule D T ⟨fun i => a*l.coeff i + b*r.coeff i,a*l.rhs+b*r.rhs⟩
  | divide {l} : l ∈ T → (d : ℕ) → 0 < d → (∀ i, (d:ℤ) ∣ l.coeff i) →
      Rule D T ⟨fun i => l.coeff i / d,-((-l.rhs)/(d:ℤ))⟩

inductive Proof [DecidableEq A] (D : Split N A) : ℕ → Set (Line (Var N A)) → Prop
  | start : Proof D 0 ∅
  | step {k T l} : Proof D k T → Rule D T l → Proof D (k+1) (insert l T)

def Refutes [DecidableEq A] (D : Split N A) (L : ℕ) :=
  ∃ T, Proof D L T ∧ ∃ r : ℤ, 0 < r ∧ (⟨fun _ => 0,r⟩ : Line (Var N A)) ∈ T

end Sudan.CP
