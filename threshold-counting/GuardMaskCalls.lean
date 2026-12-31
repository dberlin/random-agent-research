module
public import GuardMaskDictionary

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Generated
open Finset Counted ProjectionGuard ProjectionGuard.GuardPanel
open scoped Classical

/-- The producer runs on row masks, not on proofs of independence or
solutions of span tests. Its cost must include reading its inputs and
writing its answer. Only actually visited masks require a guarantee. -/
structure Supplies {I J : Type} (L E : I → J → ℚ) (get : Finset I → Counted (Finset J))
    (d : ℕ) : Prop where
  small : ∀ s : IndependentSet (realRows L), (get s.val).val.card ≤ d*s.val.card
  off : ∀ s : IndependentSet (realRows L), ∀ (j : I) (α : I → ℝ), j ∉ s.val →
    realRows L j = ∑ i ∈ s.val, α i • realRows L i →
      ∃ t : Finset J, t.card ≤ d ∧ ∀ k ∉ (get s.val).val, k ∉ t →
        realRows E j k - ∑ i ∈ s.val, α i * realRows E i k = 0

variable {I J : Type} {L E : I → J → ℚ} {get : Finset I → Counted (Finset J)} {d : ℕ}

def Supplies.use (ok : Supplies L E get d) : Sparse2.SparseDiff (realRows L) (realRows E) d where
  pin s := (get s.val).val
  pin_card := ok.small
  sparse := ok.off

variable [Fintype I] [Fintype J] [DecidableEq I]

/-- Both rosters of the scaled execution: once when preparing each
independent set and once for every signed term. The producer itself
receives the original row indices. -/
def pass (L : I → J → ℚ) (M : I → ℕ) (get : Finset I → Counted (Finset J)) :=
  (∑ z : Term (realRows (scale L M)), (get z.1.val).cost) +
  (∑ s : IndependentSet (realRows (scale L M)), (get s.val).cost)

theorem pass_bound (M : I → ℕ) (pos : ∀ i, 0 < M i) {t : ℕ}
    (bound : ∀ s : IndependentSet (realRows L), (get s.val).cost ≤ t) :
    pass L M get ≤ 2 * termsA L * t := by
  have one (s : IndependentSet (realRows (scale L M))) : (get s.val).cost ≤ t :=
    bound ⟨s.val,(independent L M pos _).mp s.property⟩
  rw [← terms L M pos,← card_terms]
  exact roster_cost
    (fun z : Term (realRows (scale L M)) => (get z.1.val).cost)
    (fun s : IndependentSet (realRows (scale L M)) => (get s.val).cost)
    t (fun z => one z.1) one (independent_count (scale L M))

end ThresholdCounting.Gcost.CertifiedRows.Generated
end
