module
public import CubeDegree

@[expose] public section
namespace PartialComposition.Quantum
open Finset
open scoped Classical
noncomputable section

/-- Address (including an idle address), answer qubit, private register. -/
abbrev Basis (I B : Type) := Option I × Bool × B
abbrev State (I B : Type) := Cube I → Basis I B → ℂ

variable {I B : Type}

def oracle (x : Cube I) (a : Basis I B) : Basis I B :=
  (a.1, if a.1.elim false x then !a.2.1 else a.2.1, a.2.2)

theorem oracle_twice (x : Cube I) : Function.Involutive (oracle (B:=B) x) := by
  rintro ⟨j,b,z⟩
  cases h : j.elim false x <;> simp [oracle,h]

def basisState (a : Basis I B) : Basis I B → ℂ := fun j => if j = a then 1 else 0

variable [Fintype I] [Fintype B]

def mass (v : Basis I B → ℂ) := ∑ a, Complex.normSq (v a)

def applyGate (U : Basis I B → Basis I B → ℂ) (v : Basis I B → ℂ) (j : Basis I B) :=
  ∑ a, U j a * v a

/-- A complex linear isometry of a finite register to itself. -/
def Unitary (U : Basis I B → Basis I B → ℂ) := ∀ v, mass (applyGate U v) = mass v

/-- The same initial state and intervening gates are used on every input. -/
inductive Reach (I B : Type) [Fintype I] [Fintype B] : ℕ → State I B → Prop
  | start (a : Basis I B) : Reach I B 0 (fun _ => basisState a)
  | gate {t ψ} (h : Reach I B t ψ) (U : Basis I B → Basis I B → ℂ) (unitary : Unitary U) :
      Reach I B t (fun x => applyGate U (ψ x))
  | query {t ψ} (h : Reach I B t ψ) : Reach I B (t+1) (fun x j => ψ x (oracle x j))

variable {t : ℕ} {ψ : State I B}

theorem Reach.normalized (h : Reach I B t ψ) (x : Cube I) : mass (ψ x) = 1 := by
  induction h with
  | start a => simp [mass, basisState, apply_ite Complex.normSq]
  | gate h U u ih => exact (u _).trans ih
  | @query _ prev h ih =>
    let e : Equiv.Perm (Basis I B) := ⟨oracle x, oracle x, oracle_twice x, oracle_twice x⟩
    exact (Equiv.sum_comp e (fun j => Complex.normSq (prev x j))).trans ih

/-- Input-independent reversible permutations are special cases of gates. -/
theorem Reach.relabel (h : Reach I B t ψ) (e : Equiv.Perm (Basis I B)) :
    Reach I B t (fun x j => ψ x (e.symm j)) := by
  let U : Basis I B → Basis I B → ℂ := fun j a => if a = e.symm j then 1 else 0
  have perm (v : Basis I B → ℂ) : applyGate U v = fun j => v (e.symm j) := by
    funext j
    simp [applyGate,U,ite_mul]
  have unitary : Unitary U := by
    intro v
    rw [perm]
    exact e.symm.sum_comp (fun j => Complex.normSq (v j))
  simpa only [perm] using h.gate U unitary

def probability (color : Basis I B → Bool) (v : Basis I B → ℂ) (b : Bool) :=
  ∑ j, if color j = b then Complex.normSq (v j) else 0

theorem probability_nonneg (color : Basis I B → Bool) (v : Basis I B → ℂ) (b : Bool) :
    0 ≤ probability color v b := by
  apply sum_nonneg; intro j _; split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

theorem probability_sum (color : Basis I B → Bool) (v : Basis I B → ℂ) :
    probability color v true + probability color v false = mass v := by
  unfold probability mass
  rw [← sum_add_distrib]
  apply sum_congr rfl; intro j _
  cases color j <;> simp

def Computes (f : Promise (Cube I)) (t : ℕ) :=
  ∃ (B : Type) (inst : Fintype B), letI := inst
    ∃ (ψ : State I B) (color : Basis I B → Bool),
      Reach I B t ψ ∧ ∀ x b, f x = some b → 2/3 ≤ probability color (ψ x) b

#check Reach.normalized
#print axioms Reach.normalized
#check Reach.relabel
#print axioms Reach.relabel
#check probability_sum
#print axioms probability_sum
end
end PartialComposition.Quantum
