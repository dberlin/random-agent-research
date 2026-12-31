module
public import GuardResponse
public import GcostGrowth
public import RecoverField

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.Query
open Filter Real ProductPanel ProjectionGuard ProjectionGuard.GuardPanel Certified.Records

/-- The supplied input may vary with the number of bits. No witness for
an event, sign margin, rank, or column sparsity is part of the record. -/
structure Circuit (K : Type) (d v : ℕ) where
  s : ℕ
  L : Matrix (Fin s) (Fin v) ℚ
  E : Matrix (Fin s) (Fin v) ℚ
  θ : Fin s → ℚ
  β : K → Fin s → ℚ
  τ : K → ℚ
  μ : Fin v → Bool → ℚ
  ε : ℚ
  sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d
  law : ∀ i b, 0 ≤ μ i b
  total : ∀ i, ∑ b, μ i b = 1
  pos : 0 < ε
  one : ε ≤ 1

variable {K : Type} [Fintype K] {d v : ℕ} (C : Circuit K d v)

def Circuit.size := sourceSize C.L C.E C.θ C.β C.τ C.μ C.ε

variable [DecidableEq K]

def Circuit.publish := rationalList C.L C.E C.θ C.β C.τ C.sparse C.μ C.pos

def Circuit.query (ko : Order K) (table : Certified.Records.Query) :=
  ask C.L C.E C.θ C.β C.τ ko C.publish.val table

variable [Nonempty K]

/-- The rank in the coarse execution estimate is the actual rational
matrix rank. No conversion of the precision to an integer power is needed. -/
theorem Circuit.coarse (ko : Order K) (po : Order (K → Bool)) (event : (K → Bool) → Bool) :
    C.publish.cost + (C.query ko (truth ko po event)).cost ≤
      (C.size^(C.L.rank+Fintype.card K) + ⌈1/C.ε⌉₊)^((15*(exponent7+1))*2^d) := by
  have rank : Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows C.L))) = C.L.rank := by
    change Module.finrank ℝ (Submodule.span ℝ (Set.range (C.L.map (Rat.castHom ℝ)).row)) = _
    rw [← Matrix.rank_eq_finrank_span_row,ImplicitRecovery.rank_cast_real]
  have h := (guarded_response C.L C.E C.θ C.β C.τ C.sparse C.μ C.pos C.law C.total C.one).2.2.2 ko po event
  rw [← rank]
  exact h.2.2.2.1.trans h.2.2.2.2

/-- Theorem 7, subexponential regime with fixed `K,d`. The exceptional
initial segment of dimensions does not depend on the subsequent event
or on the order in which its truth table is presented. -/
theorem guarded_subexponential (A : ∀ v, Circuit K d v) (p : ℕ)
    (size : ∀ᶠ v in atTop, (A v).size ≤ v^p)
    (rank : ∀ δ : ℝ, 0 < δ → ∀ᶠ v in atTop, ((A v).L.rank : ℝ)*log v ≤ δ*v)
    (precision : ∀ δ : ℝ, 0 < δ → ∀ᶠ v in atTop, log ((1/(A v).ε : ℚ) : ℝ) ≤ δ*v)
    (η : ℝ) (positive : 0 < η) :
    ∀ᶠ v in atTop, ∀ (ko : Order K) (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let C := A v
      let out := C.query ko (truth ko po event)
      ((C.publish.cost + out.cost : ℕ) : ℝ) ≤ exp (η*v) := by
  have h := subexponential (fun v => (A v).size) (fun v => (A v).L.rank) (fun v => (A v).ε)
    p (Fintype.card K) ((15*(exponent7+1))*2^d) size
    (Eventually.of_forall fun v => ⟨(A v).pos,(A v).one⟩) rank precision η positive
  filter_upwards [h] with v hv ko po event
  exact (Nat.cast_le.mpr ((A v).coarse ko po event)).trans hv

end ThresholdCounting.Gcost.Query
