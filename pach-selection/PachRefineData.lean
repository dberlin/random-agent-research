module

public import PachRecovery
public import PachRate

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix Real MeasureTheory Metric WithLp
open scoped Pointwise
variable {d : ℕ} {κ : Fin d → Type*}

abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
abbrev Vec (d : ℕ) := Fin d → ℝ

def body (y : ∀ i, κ i → Vec d) (i : Fin d) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (Set.range (fun j => toLp 2 (y i j)) ∪ Set.range (fun j => -toLp 2 (y i j)))

def radius (y : ∀ i, κ i → Vec d) (δ : ℝ) (i : Fin d) : ℝ :=
  (volume.real (body y i + closedBall 0 δ) / ballKappa d) ^ (1/(d:ℝ))

def floorRadius (y : ∀ i, κ i → Vec d) (δ f : ℝ) (i : Fin d) := max (radius y δ i) (δ^f)

def narrow (y : ∀ i, κ i → Vec d) (δ l : ℝ) := univ.filter fun i => radius y δ i < δ^l

def paidLog (y : ∀ i, κ i → Vec d) (δ f : ℝ) := ∑ i, log (floorRadius y δ f i)

def mixed (A : Fin d → Mat d) := (momentPencil A).coeff (groupedExponent d)

variable [∀ i, Fintype (κ i)]

def average (Q : ∀ i, κ i → Mat d) (L : ∀ i, κ i → ℝ) (i : Fin d) := ∑ j, L i j • Q i j

def law (L : ∀ i, κ i → ℝ) : Prop := (∀ i j, 0 ≤ L i j) ∧ ∀ i, ∑ j, L i j = 1

structure Lists (Q : ∀ i, κ i → Mat d) (y : ∀ i, κ i → Vec d) (L : ∀ i, κ i → ℝ) (δ : ℝ) : Prop where
  psd : ∀ i j, (Q i j).PosSemidef
  tr : ∀ i j, (Q i j).trace ≤ 1
  dom : ∀ i j, (Q i j - vecMulVec (y i j) (y i j)).PosSemidef
  nn : ∀ i j, 0 ≤ L i j
  sub : ∀ i, ∑ j, L i j ≤ 1
  iso : (1 - ∑ i, average Q L i).PosSemidef
  deficit : (d:ℝ) - ∑ i, (average Q L i).trace ≤ 1/(d:ℝ)^8
  mass : ∀ i, 1-10*δ^2 ≤ ∑ j, L i j * (y i j ⬝ᵥ y i j)

def Comparison (Q : ∀ i, κ i → Mat d) (y : ∀ i, κ i → Vec d) (δ f l lam c C : ℝ) : Prop :=
  ∃ p : ∀ i, κ i → ℝ, law p ∧
    exp (2*(paidLog y δ f + if -(d:ℝ) ≤ paidLog y δ f then
      c*(narrow y δ l).card*log (1/δ) - C*d*lam else 0.4*d)) ≤ mixed (average Q p)

end PachSelection.Refine
