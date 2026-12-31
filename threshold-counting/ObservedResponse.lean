module
public import ObservedPrices
public import GcostGrowth

@[expose] public section
noncomputable section
namespace ThresholdCounting.Recover.Observed
open Matrix Filter ProductPanel
open ThresholdCounting.Gcost

variable {K : Type} [Fintype K] [DecidableEq K] [Nonempty K] {d v : ℕ} {C : Input K d v}
    {L E : Matrix (Fin C.s) (Fin v) ℚ}

/-- The counting consequence of Theorem 8 including an arbitrary later
query. No polynomial in the observed input is hidden inside the exponent
of the rank-only recovery factor. -/
theorem Promise.response (h : Promise C L E) :
    C.setup.val = (L,E) ∧ C.setup.cost ≤ recoveryCap L.rank (inputSize C.W d C.γ) ∧
    0 < ProjectionGuard.GuardList.length (K → Bool) C.ε ∧
    (∀ j, 0 < wordMass (A:=fun _ : Fin v => Bool) C.μ (C.publish.val j)) ∧
    ∀ (ko : Order K) (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let out := C.read ko (Certified.Records.truth ko po event)
      let n := C.size
      let r := L.rank
      let total := C.setup.cost + C.publish.cost + out.cost
      out.val = eventFrequency (A:=fun _ : Fin v => Bool) C.publish.val (C.accept event) ∧
      out.val ∈ Set.Icc (0:ℚ) 1 ∧
      |out.val - eventMass (A:=fun _ : Fin v => Bool) C.μ (C.accept event)| ≤ C.ε ∧
      total ≤ recoveryCap r n + (n+C.overhead L)^(12*((exponent7+1)*2^d)) ∧
      total ≤ (n^(r+Fintype.card K)+⌈1/C.ε⌉₊)^(14001*((exponent7+1)*2^d)) := by
  obtain ⟨pos,supp,_,accuracy⟩ := h.sample
  refine ⟨h.setup.1,h.setup.2,pos,supp,fun ko po event => ?_⟩
  intro out n r total
  have exactValue : out.val = eventFrequency (A:=fun _ : Fin v => Bool) C.publish.val (C.accept event) :=
    (h.read ko po event).1
  rw [exactValue]
  exact ⟨rfl,eventFrequency_mem pos _ _,accuracy event,(h.prices ko po event).2.2.2⟩

/-- The row dimension, column error budget and all circuit data may vary.
Only `K` and the row error budget are fixed. The size hypothesis refers
to the observations, never to the hidden pair in the eventual promise. -/
theorem observed_subexponential (A : ∀ v, Input K d v) (r : ℕ → ℕ) (p : ℕ)
    (promised : ∀ᶠ v in atTop, ∃ L E, Promise (A v) L E ∧ L.rank = r v)
    (size : ∀ᶠ v in atTop, (A v).size ≤ v^p)
    (rank : ∀ δ : ℝ, 0 < δ → ∀ᶠ v in atTop, (r v : ℝ) * Real.log v ≤ δ*v)
    (precision : ∀ δ : ℝ, 0 < δ → ∀ᶠ v in atTop, Real.log ((1/(A v).ε : ℚ) : ℝ) ≤ δ*v)
    (η : ℝ) (positive : 0 < η) :
    ∀ᶠ v in atTop, ∀ (ko : Order K) (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let C := A v
      let out := C.read ko (Certified.Records.truth ko po event)
      ((C.setup.cost + C.publish.cost + out.cost : ℕ) : ℝ) ≤ Real.exp (η*v) := by
  have valid : ∀ᶠ v in atTop, 0 < (A v).ε ∧ (A v).ε ≤ 1 := by
    filter_upwards [promised] with v hv
    obtain ⟨_,_,h,_⟩ := hv
    exact ⟨(A v).pos,h.one⟩
  have h := subexponential (fun v => (A v).size) r (fun v => (A v).ε) p (Fintype.card K)
    (14001*((exponent7+1)*2^d)) size valid rank precision η positive
  filter_upwards [h,promised] with v hv cert ko po event
  obtain ⟨L,E,ok,eq⟩ := cert
  rw [← eq] at hv
  exact (Nat.cast_le.mpr (ok.prices ko po event).2.2.2.2).trans hv

end ThresholdCounting.Recover.Observed
