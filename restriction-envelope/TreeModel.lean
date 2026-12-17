import LevelCharge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

noncomputable section
namespace RestrictionEnvelope.Tree
open Real Finset
open scoped Classical
variable {Ω ι α κ : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι]

def logTwo (x : ℝ) := log x / log 2

def binary (p : ℝ) := -(p * logTwo p + (1-p) * logTwo (1-p))

def gap := 1 - binary (1/4)

/-- Posterior mass of one bit, after fixing both the exterior and the label. -/
def posterior (w : Ω → ℝ) (X : Ω → ι → Bool) (L : Ω → α) (F : Finset ι)
    (x : Ω) (i : ι) (b : Bool) : ℝ :=
  fibreMass w (fun y => (observation X L F y, X y i)) (observation X L F x, b) /
    fibreMass w (observation X L F) (observation X L F x)

def Own (w : Ω → ℝ) (X : Ω → ι → Bool) (L : Ω → α) (F : Finset ι)
    (x : Ω) (i : ι) : Prop := ∃ b, posterior w X L F x i b ≤ 1/4

def volume (w : Ω → ℝ) (J : Ω → Finset ι) := ∑ x, w x * ((J x).card:ℝ)

def transition (γ : ℝ) (a b : Bool) := if b = a then 1-γ else γ

def outputLaw (w : Ω → ℝ) (X : Ω → ι → Bool) (J : Ω → Finset ι) (γ : ℝ)
    (z : Ω × (ι → Bool)) : ℝ :=
  w z.1 * ∏ i, transition (if i ∈ J z.1 then γ else 0) (X z.1 i) (z.2 i)

/-- Each nonempty node is identified with its set of leaf labels. Repeated
nodes on paths with a single nonempty child can be charged at every depth. -/
structure Levels (κ : Type) [Fintype κ] [DecidableEq κ] (h : ℕ) where
  atDepth : Fin (h+1) → Finset (Finset κ)
  disjoint : ∀ d, (atDepth d : Set (Finset κ)).PairwiseDisjoint id
  filled : ∀ d I, I ∈ atDepth d → I.Nonempty
  leaves : atDepth (Fin.last h) = univ.image (fun j => {j})

variable [Fintype κ] [DecidableEq κ] {h : ℕ}

def allowed (w : Ω → ℝ) (X : Ω → ι → Bool) (L : κ → Ω → α)
    (C : Finset (Finset κ)) (F : Finset ι) (x : Ω) :=
  F.filter fun i => ∀ I ∈ C, ¬ Own w X (labelTuple L I) F x i

def Levels.nodes (T : Levels κ h) := univ.biUnion T.atDepth

def Levels.Choices (T : Levels κ h) (D R : ℕ) (C : Finset (Finset κ)) :=
  C ⊆ T.nodes ∧ C.card ≤ R+1 ∧ (univ \ C.biUnion id).card ≤ D

end RestrictionEnvelope.Tree
