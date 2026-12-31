module

public import DenseHCGraph
public import DenseHCCircuit
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

namespace DenseHC.Factor

variable {V : Type}

def graphOf (x : V × V → Bool) : DGraph V := fun i j => x (i,j) = true

def Legal (u : Bool) (G : DGraph V) : Prop :=
  (∀ i, ¬ G i i) ∧ (u = true → ∀ i j, G i j → G j i)

def Contains (G R : DGraph V) : Prop := ∀ i j, R i j → G i j

theorem Contains.tour {G R : DGraph V} (h : Contains G R) (hr : Hamiltonian R) :
    Hamiltonian G := by
  obtain ⟨f, he, hc⟩ := hr
  exact ⟨f, fun i => h i _ (he i), hc⟩

def Regular (R : DGraph V) (D : ℕ) : Prop :=
  ∀ v, Nat.card {x // R v x} = D ∧ Nat.card {x // R x v} = D

def Dense (α : ℝ) (R : DGraph V) : Prop :=
  ∃ D : ℕ, α * Nat.card V ≤ D ∧ Regular R D

def Supplied (α : ℝ) (u : Bool) (G R : DGraph V) : Prop :=
  Legal u G ∧ Contains G R ∧ Dense α R

def HasFactor (α : ℝ) (G : DGraph V) : Prop :=
  ∃ R, Contains G R ∧ Dense α R

theorem Supplied.loopless {α : ℝ} {u : Bool} {G R : DGraph V} (h : Supplied α u G R) :
    Legal false R := ⟨fun i hi => h.1.1 i (h.2.1 i i hi), by simp⟩

/-- Real cardinalities for comparison to the unrounded robust-expansion thresholds. -/
noncomputable def size (S : V → Prop) : ℝ := Nat.card {v // S v}

noncomputable def outTo (G : DGraph V) (v : V) (S : V → Prop) : ℝ :=
  size fun x => S x ∧ G v x

noncomputable def inFrom (G : DGraph V) (v : V) (S : V → Prop) : ℝ :=
  size fun x => S x ∧ G x v

/-- Ordered shores, even when the underlying sets of physical vertices overlap.
The absolute gain and neighbor threshold are both `gain`. -/
def Expansion (G : DGraph V) (X Y : V → Prop) (gain τ : ℝ) : Prop :=
  ∀ S : V → Prop, (∀ i, S i → X i) → τ * size X ≤ size S →
    size S ≤ (1 - τ) * size X →
    size S + gain ≤ size (fun j => Y j ∧ gain ≤ inFrom G j S)

structure Labels (V I : Type) where
  row : V → I
  col : V → I

namespace Labels
variable {I : Type} (p : Labels V I)

def X (i : I) (v : V) : Prop := p.row v = i

def Y (i : I) (v : V) : Prop := p.col v = i

def map {J : Type} (f : I → J) : Labels V J := ⟨f ∘ p.row, f ∘ p.col⟩

end Labels

/-- The five clauses on pp. 7–8 of Lo–Patel–Yıldız, arXiv:2309.11677v3.
In particular, exceptions are counted separately in each intersection cell. -/
structure Partition {k : ℕ} (R : DGraph V) (D : ℕ) (ρ ν τ : ℝ)
    (p : Labels V (Fin k)) : Prop where
  expands : ∀ i, Expansion R (p.X i) (p.Y i) (ν * (size (p.X i) + size (p.Y i))) τ
  maximal : ∀ v i, outTo R v (p.Y i) ≤ outTo R v (p.Y (p.row v)) ∧
    inFrom R v (p.X i) ≤ inFrom R v (p.X (p.col v))
  minimum : ∀ v, (D : ℝ) / k ≤ outTo R v (p.Y (p.row v)) ∧
    (D : ℝ) / k ≤ inFrom R v (p.X (p.col v))
  paired : ∀ i, |size (p.X i) - size (p.Y i)| ≤ 2 * ρ * Nat.card V
  exceptions : ∀ i j, size (fun v => p.X i v ∧ p.Y j v ∧
    (outTo R v (p.Y i) < D - 2 * ρ * Nat.card V ∨
     inFrom R v (p.X j) < D - 2 * ρ * Nat.card V)) ≤ 2 * ρ * Nat.card V
  parts : (k : ℝ) ≤ Nat.card V / ((D : ℝ) - 2 * ρ * Nat.card V)

/-- Theorem 3.5, used only for `0 < τ < 1`. The scale function is selected
before the threshold order, not after the input or its degree. -/
def LPY35 : Prop :=
  ∀ α τ : ℝ, 0 < α → 0 < τ → τ < 1 → ∀ f : ℝ → ℝ,
    MonotoneOn f (Set.Ioo 0 1) → Set.MapsTo f (Set.Ioo 0 1) (Set.Ioo 0 1) →
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n : ℕ, n₀ ≤ n → ∀ D : ℕ, α * n ≤ D →
    ∀ R : DGraph (Fin n), Legal false R → Regular R D →
    ∃ ρ ν : ℝ, 1 / (n₀ : ℝ) ≤ ρ ∧ ρ ≤ ν ∧ ν ≤ τ ∧ ρ ≤ f ν ∧ 1 / (n₀ : ℝ) ≤ f ρ ∧
    ∃ k : ℕ, ∃ p : Labels (Fin n) (Fin k), Partition R D ρ ν τ p

/-- Theorem 4.2, p. 9. The order here is that of the auxiliary digraph,
not the ambient graph. Quantifiers expand `1/n ≪ ν ≤ τ ≪ γ < 1`. -/
def LPY42 : Prop :=
  ∀ γ : ℝ, 0 < γ → γ < 1 → ∃ t : ℝ, 0 < t ∧ ∀ τ : ℝ, 0 < τ → τ ≤ t →
    ∀ ν : ℝ, 0 < ν → ν ≤ τ → ∃ n₀ : ℕ, ∀ (U : Type) [Fintype U],
    n₀ ≤ Nat.card U → ∀ G : DGraph U, Legal false G →
    Expansion G (fun _ => True) (fun _ => True) (ν * Nat.card U) τ →
    (∀ v, γ * Nat.card U ≤ Nat.card {x // G v x} ∧ γ * Nat.card U ≤ Nat.card {x // G x v}) →
    Hamiltonian G

end DenseHC.Factor
