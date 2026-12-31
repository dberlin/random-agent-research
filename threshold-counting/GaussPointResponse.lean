module
public import GaussPointBudget

@[expose] public section
noncomputable section
namespace ThresholdCounting.Normal.Family
open ProductPanel MeasureTheory

variable {I F : Type} [Fintype I] [DecidableEq I] [Fintype F] [DecidableEq F] [Nonempty F]
  {K : F → Type} [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {J : ∀ i, K i → Type} [∀ i k, Fintype (J i k)] [∀ i k, DecidableEq (J i k)]
  (io : Order I) (fo : Order F) (ko : ∀ i, Order (K i)) (js : ∀ i k, Order (J i k))
  (f : ∀ i k, J i k → Monomial I) (a : ∀ i, K i → ℚ) {ε : ℚ} (he : 0 < ε)

/-- One Gaussian-family list answers every later marginal event. The
publication and per-query costs refer to the very same rational list;
the answer is not defined via the intermediate finite-product solver. -/
theorem point_response (hr : ε ≤ 1) :
    let z := run io fo ko js f a he
    let N := rawSize io ko js f a ε
    0 < z.val.length ∧ z.val.length = size K ε ∧
    (z.val.length : ℚ) ≤ 65 * ((Families.patterns K : ℚ) + Nat.log 2 (Fintype.card F)) / ε^2 ∧
    z.cost ≤ N^familyExponent (count K) (degree f) ∧
    ∀ (i : F) (po : Order (K i → Bool)) (event : (K i → Bool) → Bool),
      let out := Read.ask io fo ko js f a z.val i (Certified.Records.truth (ko i) po event)
      out.val = eventFrequency z.val.get
        (event ∘ comparisons (A:=fun _ : I => ℚ) eval (f i) (a i)) ∧
      out.val ∈ Set.Icc (0:ℚ) 1 ∧
      |(∫ x, Independent.query (f i) (a i) event x ∂Measure.pi (fun _ => standard)) -
        (out.val : ℝ)| ≤ (ε : ℝ) ∧
      out.cost ≤ (envelope (N ^ meshExponent (degree f)) (count K))^128 := by
  obtain ⟨pos,len,bound,acc⟩ := run_spec io fo ko js f a he hr
  intro z N
  refine ⟨pos,len,bound,run_cost io fo ko js f a he hr,fun i po event => ?_⟩
  intro out
  have hv := Read.ask_val io fo ko js f a z.val i po event
  refine ⟨hv,?_,?_,Read.read_budget io fo ko js f a he i po event⟩
  · unfold out
    rw [hv]
    exact eventFrequency_mem pos _ _
  · unfold out
    rw [hv]
    exact acc i event

end ThresholdCounting.Normal.Family
