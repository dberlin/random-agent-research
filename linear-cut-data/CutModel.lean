module
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace LinearCutData

/-- `true` places an internal vertex on the source side. -/
abbrev Cut (n : ℕ) := Fin n → Bool

/-- The source arcs have capacities `a i * λ + b i * μ`; the other
    capacities are fixed. Zero denotes an absent arc. -/
structure Network (n : ℕ) where
  a : Fin n → ℕ
  b : Fin n → ℕ
  sink : Fin n → ℕ
  arc : Fin n → Fin n → ℕ

variable {n : ℕ}

def outside (f : Fin n → ℕ) (x : Cut n) : ℕ := ∑ i, if x i then 0 else f i

def fixedCost (G : Network n) (x : Cut n) : ℕ :=
  ∑ i, if x i then G.sink i + outside (G.arc i) x else 0

noncomputable def cost (G : Network n) (l m : ℝ) (x : Cut n) : ℝ :=
  fixedCost G x + l * outside G.a x + m * outside G.b x

def Exposes (G : Network n) (x : Cut n) (l m : ℝ) : Prop :=
  ∀ y, y ≠ x → cost G l m x < cost G l m y

theorem outside_le (f : Fin n → ℕ) (x : Cut n) : outside f x ≤ ∑ i, f i := by
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

/-- Two parallel affine objectives cannot each win strictly. -/
theorem slope_obstruction (G : Network n)
    (hall : ∀ x : Cut n, ∃ l m, Exposes G x l m) :
    2^n ≤ ((∑ i, G.a i) + 1) * ((∑ i, G.b i) + 1) := by
  let f (x : Cut n) : Fin ((∑ i, G.a i) + 1) × Fin ((∑ i, G.b i) + 1) :=
    (⟨_,Nat.lt_succ_of_le (outside_le G.a x)⟩, ⟨_,Nat.lt_succ_of_le (outside_le G.b x)⟩)
  have hinj : Function.Injective f := by
    intro x y eq
    have ha : outside G.a x = outside G.a y := congrArg (fun z => z.1.val) eq
    have hb : outside G.b x = outside G.b y := congrArg (fun z => z.2.val) eq
    by_contra ne
    obtain ⟨l,m,h⟩ := hall x
    obtain ⟨u,v,k⟩ := hall y
    have h₁ := h y (Ne.symm ne)
    have h₂ := k x ne
    unfold cost at h₁ h₂
    rw [ha,hb] at h₁ h₂
    linarith
  simpa [Cut, Fintype.card_fun] using Fintype.card_le_of_injective f hinj

theorem integer_precision (G : Network n) (B : ℕ)
    (h : ∀ i, G.a i ≤ 2^B ∧ G.b i ≤ 2^B)
    (hall : ∀ x : Cut n, ∃ l m, Exposes G x l m) :
    2^n ≤ (n * 2^B + 1)^2 := by
  have ha : (∑ i, G.a i) ≤ n * 2^B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  have hb : (∑ i, G.b i) ≤ n * 2^B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)
  rw [sq]
  exact (slope_obstruction G hall).trans
    (Nat.mul_le_mul (Nat.add_le_add_right ha 1) (Nat.add_le_add_right hb 1))

end LinearCutData
