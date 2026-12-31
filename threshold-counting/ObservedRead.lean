module
public import ObservedCircuit

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed
open Matrix Submodule ImplicitRecovery ProjectionGuard ProjectionGuard.GuardPanel ProductPanel
open ThresholdCounting.Gcost

variable {K : Type} {d v : ℕ} {C : Input K d v} {L E : Matrix (Fin C.s) (Fin v) ℚ}

def recoveryCap (r n : ℕ) := ((r+2)^(r+1))^4000 * n^10000

theorem Promise.setup (h : Promise C L E) : C.setup.val = (L,E) ∧
    C.setup.cost ≤ recoveryCap L.rank (inputSize C.W d C.γ) :=
  recover_cost h.sum rfl h.rows h.cols h.distance

variable [Fintype K] [DecidableEq K]

theorem Promise.publication (h : Promise C L E) : C.publish =
    rationalList L E C.θ C.β C.τ (support_of_rows E h.rows) C.μ C.pos := by
  have replace (p : Matrix (Fin C.s) (Fin v) ℚ × Matrix (Fin C.s) (Fin v) ℚ)
      (hp : p = (L,E)) (ok : ∀ i, hammingNorm (p.2.row i) ≤ d) :
      rationalList p.1 p.2 C.θ C.β C.τ (support_of_rows p.2 ok) C.μ C.pos =
        rationalList L E C.θ C.β C.τ (support_of_rows E h.rows) C.μ C.pos := by
    subst p
    rfl
  exact replace _ h.setup.1 C.sparse

def Input.accept (C : Input K d v) (event : (K → Bool) → Bool) (x : Fin v → Bool) :=
  event (test C.β C.τ (test C.W C.θ x))

/-- The cost of a row sum is saved when its result is an input. -/
theorem stored_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {L E W : I → J → ℚ} (h : W = L+E)
    (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ) (ko : Order K)
    {m : ℕ} (xs : Fin m → J → Bool) (table : Certified.Records.Query) :
    let out := EmpiricalAnswer.run (Query.row W θ β τ ko xs table)
    let q := Query.ask L E θ β τ ko xs table
    out.val = q.val ∧ out.cost ≤ q.cost := by
  subst W
  constructor
  · simp only [Query.ask,Counted.bind_val,ThresholdCounting.Gcost.csumRows_val]
  · simp only [Query.ask,Counted.bind_cost,ThresholdCounting.Gcost.csumRows_val]
    exact Nat.le_add_left _ _

/-- Reading the stored words evaluates the *observed* comparison, including
zero ties. The reducing proof can drop the row-sum charge since the sum
is already supplied, regardless of the size of either hidden matrix. -/
theorem Promise.read (h : Promise C L E) (ko : Order K) (po : Order (K → Bool))
    (event : (K → Bool) → Bool) :
    let out := C.read ko (Certified.Records.truth ko po event)
    out.val = eventFrequency (A:=fun _ : Fin v => Bool) C.publish.val (C.accept event) ∧
    out.cost ≤ base L E C.θ C.β C.τ C.μ C.ε ^ 128 := by
  have b : Budget L E C.θ C.β C.τ C.μ C.ε (base L E C.θ C.β C.τ C.μ C.ε) :=
    budget_of_base C.pos h.one le_rfl
  have val := Query.ask_value L E C.θ C.β C.τ ko C.publish.val po event
  have price := Query.ask_price b ko C.publish.val po event
  have accept : C.accept event = event ∘ GuardList.answer L E C.θ C.β C.τ := by
    funext x
    unfold Input.accept
    rw [h.sum]
    rfl
  obtain ⟨same,cheaper⟩ := stored_sum (I:=Fin C.s) (J:=Fin v) (W:=C.W) (L:=L) (E:=E)
    h.sum C.θ C.β C.τ ko C.publish.val (Certified.Records.truth ko po event)
  rw [accept]
  exact ⟨same.trans val,cheaper.trans price⟩

/-- Preparation and one subsequent response, before converting the
internal record length to an observed-record bound. -/
theorem Promise.sample [Nonempty K] (h : Promise C L E) :
    let z := C.publish
    0 < GuardList.length (K → Bool) C.ε ∧
    (∀ j, 0 < wordMass (A:=fun _ : Fin v => Bool) C.μ (z.val j)) ∧
    z.cost ≤ base L E C.θ C.β C.τ C.μ C.ε ^ (exponent7 * 2^d) ∧
    ∀ event : (K → Bool) → Bool,
      |eventFrequency (A:=fun _ : Fin v => Bool) z.val (C.accept event) -
        eventMass (A:=fun _ : Fin v => Bool) C.μ (C.accept event)| ≤ C.ε := by
  obtain ⟨pos,supp,acc,fee,_⟩ := rational_list_clock L E C.θ C.β C.τ (support_of_rows E h.rows) C.μ
    h.law h.total C.pos h.one
  rw [h.publication]
  refine ⟨pos,supp,fee,fun event => ?_⟩
  unfold Input.accept
  rw [h.sum]
  exact acc event

end ThresholdCounting.Recover.Observed
