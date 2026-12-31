module

public import ProductLawConverse
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open ProductLaw Finset
open scoped Classical

abbrev Alice (I B : Type) := Cube (I × B)
abbrev Bob (I B : Type) := (I → B) × Cube I

def gadget {I B : Type} (x : Alice I B) (y : Bob I B) : Cube I :=
  fun i => x (i,y.1 i) == y.2 i

/-- Fix the addresses and solve for Bob's signs to force output z. -/
def signs {I B : Type} (a : I → B) (z : Cube I) (x : Alice I B) := gadget x (a,z)

lemma forced {I B : Type} (a : I → B) (z : Cube I) (x : Alice I B) :
    gadget x (a,signs a z x) = z := by
  funext i
  change (x (i,a i) == (x (i,a i) == z i)) = z i
  cases x (i,a i) <;> cases z i <;> rfl

def Valid {I B : Type} (f : Promise (Cube I)) (α : ℝ) (R : Matrix (Alice I B) (Bob I B) ℝ) :=
  (∀ x y, |R x y| ≤ 1) ∧ ∀ x y b, f (gadget x y) = some b → α ≤ sgn b * R x y

def select {I B : Type} (a : I → B) (s : Finset I) :=
  s.map (⟨fun i => (i,a i),fun _ _ h => congrArg Prod.fst h⟩ : I ↪ I × B)

lemma character {I B : Type} (a : I → B) (s : Finset I) (z : Cube I) (x : Alice I B) :
    walsh s (signs a z x) = walsh (select a s) x * walsh s z := by
  rw [walsh,walsh,select,prod_map,walsh,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change sgn (x (i,a i) == z i) = sgn (x (i,a i)) * sgn (z i)
  cases x (i,a i) <;> cases z i <;> norm_num [sgn]

variable {I B D : Type} [Fintype I] [Fintype B] [Fintype D]

lemma fiber (u : Alice I B → ℝ) (w : Cube I → ℝ) (a : I → B) (z : Cube I) :
    unifAvg (fun x => u x * w (signs a z x)) =
      ∑ s, (walshCoeff w s * walsh s z) * walshCoeff u (select a s) := by
  conv_lhs =>
    arg 1; ext x
    rw [walsh_expansion w]
  simp_rw [character,mul_sum,unifAvg_sum]
  refine sum_congr rfl fun s _ => ?_
  conv_rhs => arg 2; unfold walshCoeff
  rw [← unifAvg_mul_left]
  congr 1
  funext x
  ring

def Factors (R : Matrix (Alice I B) (Bob I B) ℝ) (U : D → Alice I B → ℝ)
    (W : D → Bob I B → ℝ) := ∀ x y, R x y = ∑ t, U t x * W t y

def restrict (W : D → Bob I B → ℝ) (a : I → B) (t : D) (z : Cube I) := W t (a,z)

def coeff (U : D → Alice I B → ℝ) (W : D → Bob I B → ℝ) (a : I → B) (s : Finset I) :=
  ∑ t, walshCoeff (restrict W a t) s * walshCoeff (U t) (select a s)

theorem expansion {R : Matrix (Alice I B) (Bob I B) ℝ} {U : D → Alice I B → ℝ}
    {W : D → Bob I B → ℝ} (h : Factors R U W) (a : I → B) (z : Cube I) :
    unifAvg (fun x => R x (a,signs a z x)) = ∑ s, coeff U W a s * walsh s z := by
  simp_rw [h _ _,unifAvg_sum]
  have e (t : D) := fiber (U t) (restrict W a t) a z
  unfold restrict at e
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [coeff,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  unfold restrict
  ring

end PartialComposition.Pattern
