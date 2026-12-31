module
public import RecoverImplicit
public import GuardQueryCost

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed
open Matrix Submodule ImplicitRecovery ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open ThresholdCounting.Gcost

/-- The observed circuit. No rank, decomposition, good orientation or
location data are needed for any of the three execution phases. -/
structure Input (K : Type) (d v : ℕ) where
  s : ℕ
  W : Matrix (Fin s) (Fin v) ℚ
  γ : ℕ
  θ : Fin s → ℚ
  β : K → Fin s → ℚ
  τ : K → ℚ
  μ : Fin v → Bool → ℚ
  ε : ℚ
  pos : 0 < ε

variable {K : Type} {d v : ℕ} (C : Input K d v)

/-- Quantities in this proposition are for correctness and cost proofs
only. In particular it is not a certificate checked by the algorithm. -/
structure Promise (L E : Matrix (Fin C.s) (Fin v) ℚ) : Prop where
  sum : C.W = L + E
  rows : ∀ i, hammingNorm (E.row i) ≤ d
  cols : ∀ j, hammingNorm (E.col j) ≤ C.γ
  distance : (DistanceAbove (span ℚ (Set.range L.row)) (2*d) ∧
       DistanceAbove (span ℚ (Set.range L.col)) (2*C.γ*(L.rank+1))) ∨
      (DistanceAbove (span ℚ (Set.range L.col)) (2*C.γ) ∧
       DistanceAbove (span ℚ (Set.range L.row)) (2*d*(L.rank+1)))
  law : ∀ i b, 0 ≤ C.μ i b
  total : ∀ i, ∑ b, C.μ i b = 1
  one : C.ε ≤ 1

def Input.setup := crecover C.W d C.γ

theorem Input.sparse : ∀ i, hammingNorm (C.setup.val.2.row i) ≤ d := by
  rw [Input.setup,crecover_val]
  exact (output_sparse C.W d C.γ).1

variable [Fintype K]

def Input.size := circuitSize C.W d C.γ C.θ C.β C.τ C.μ C.ε

def Input.overhead (L : Matrix (Fin C.s) (Fin v) ℚ) :=
  GuardPanel.star (realRows L) (bits C.W C.θ) (bits C.β C.τ) + ⌈(termsA L : ℚ)/C.ε⌉₊

variable {C} {L E : Matrix (Fin C.s) (Fin v) ℚ}

theorem Promise.source (h : Promise C L E) :
    sourceSize L E C.θ C.β C.τ C.μ C.ε ≤ C.size^11 := by
  have big : 2 ≤ C.size := by unfold Input.size circuitSize; omega
  have lower : inputSize C.W d C.γ ≤ C.size := by unfold Input.size circuitSize; omega
  unfold inputSize at lower
  have length := recovered_length h.sum rfl h.rows h.cols h.distance big (by omega) (by omega) (by omega)
  have cap : C.size^10+C.size^10 ≤ C.size^11 := by
    rw [← mul_two,pow_succ C.size 10]
    exact Nat.mul_le_mul_left _ big
  have rest : 2 + C.s + v + Fintype.card K + (∑ i, scalarBits (C.θ i)) +
      (∑ l, (scalarBits (C.τ l) + ∑ i, scalarBits (C.β l i))) +
      (∑ j, ∑ b, scalarBits (C.μ j b)) + scalarBits C.ε ≤ C.size := by
    unfold Input.size circuitSize inputSize
    omega
  have le : C.size ≤ C.size^10 := Nat.le_self_pow (by decide) _
  unfold sourceSize gdata
  simp only [Fintype.card_fin]
  omega

theorem Promise.base_eq (h : Promise C L E) :
    base L E C.θ C.β C.τ C.μ C.ε = sourceSize L E C.θ C.β C.τ C.μ C.ε + C.overhead L := by
  unfold ThresholdCounting.Gcost.base Input.overhead
  rw [h.sum]
  exact Nat.add_assoc _ _ _

variable [DecidableEq K] (C)

def Input.publish := rationalList C.setup.val.1 C.setup.val.2 C.θ C.β C.τ
  (support_of_rows _ C.sparse) C.μ C.pos

/-- Keeping the two ledger entries separate does not change the list
program, including its behavior outside the distance promise. -/
theorem Input.ledger : implicitList C.W d C.γ C.θ C.β C.τ C.μ C.pos =
    ⟨C.publish.val,C.setup.cost+C.publish.cost⟩ := rfl

/-- The later consumer reads only the original gates and the stored
words. Neither a second reconstruction nor a query-time row sum is used. -/
def Input.read (ko : Order K) (table : Certified.Records.Query) :=
  EmpiricalAnswer.run (Query.row C.W C.θ C.β C.τ ko C.publish.val table)

end ThresholdCounting.Recover.Observed
