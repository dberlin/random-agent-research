module
public import GuardQueryCost

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.Query
open ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel Certified.Records

variable {I D K : Type} [Fintype I] [DecidableEq I] [Fintype D] [DecidableEq D]
    [Fintype K] [DecidableEq K] [Nonempty K]
    (L E : I → D → ℚ) (θ : I → ℚ) (β : K → I → ℚ) (τ : K → ℚ)
    {d : ℕ} (sparse : ∀ i, (rowSupport (realRows E) i).card ≤ d)
    (μ : D → Bool → ℚ) {ε : ℚ} (he : 0 < ε)

/-- Theorem 7 on the supplied rational decomposition. The law of the
published list works simultaneously for all subsequent events. Both bit
bounds include the construction and one full read of an arbitrary event. -/
theorem guarded_response (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) (h1 : ε ≤ 1) :
    let r := Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows L)))
    let n := sourceSize L E θ β τ μ ε
    let T := base L E θ β τ μ ε
    let z := rationalList L E θ β τ sparse μ he
    0 < GuardList.length (K → Bool) ε ∧
    (∀ j, 0 < wordMass (A:=fun _ : D => Bool) μ (z.val j)) ∧
    z.cost ≤ T^(exponent7 * 2^d) ∧
    ∀ (ko : Order K) (po : Order (K → Bool)) (event : (K → Bool) → Bool),
      let f := event ∘ GuardList.answer L E θ β τ
      let a := ask L E θ β τ ko z.val (truth ko po event)
      a.val = eventFrequency (A:=fun _ : D => Bool) z.val f ∧ a.val ∈ Set.Icc (0:ℚ) 1 ∧
      |a.val - eventMass (A:=fun _ : D => Bool) μ f| ≤ ε ∧
      z.cost + a.cost ≤ T^((exponent7+1)*2^d) ∧
      T^((exponent7+1)*2^d) ≤ (n^(r + Fintype.card K) + ⌈1/ε⌉₊)^((15*(exponent7+1))*2^d) := by
  intro r n T z
  obtain ⟨pos,supp,acc,fee,_⟩ := rational_list_clock L E θ β τ sparse μ hw total he h1
  have h : Budget L E θ β τ μ ε T := budget_of_base he h1 le_rfl
  refine ⟨pos,supp,fee,fun ko po event => ?_⟩
  intro f a
  have val : a.val = eventFrequency (A:=fun _ : D => Bool) z.val f :=
    ask_value L E θ β τ ko z.val po event
  rw [val]
  refine ⟨rfl,eventFrequency_mem pos _ _,acc event,
    include_query h.two (by decide : 128 ≤ exponent7) fee (ask_price h ko z.val po event),?_⟩
  have coarse := coarse_base (L:=L) (E:=E) (θ:=θ) (β:=β) (τ:=τ) (ε:=ε) (μ:=μ)
    (r:=r) independentSet_card_le (le_refl n)
  have bound := Nat.pow_le_pow_left coarse ((exponent7+1)*2^d)
  rw [← pow_mul,← Nat.mul_assoc 15] at bound
  exact bound

end ThresholdCounting.Gcost.Query
