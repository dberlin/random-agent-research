module

public import SlackFinite
public import SlackWidths
public import SlackProtect
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack

variable {I J F : Type} [Field F] [Fintype I] [Nonempty I] [Fintype J]
    {X : I → Type} [∀ i, Fintype (X i)] (T : J → (∀ i, X i) → F) {C : ℕ}

/-- Theorem 24 from finite probes on the triangular grid. The probes need
not agree across axes, grid points, or lists. Only their price is uniform. -/
theorem nested_of_finiteProbe (hn : 3 ≤ Fintype.card I - 1)
    (probes : ∀ [∀ i, Nonempty (X i)] (i j : ℕ), j ≤ i → ∀ s : I,
      FiniteProbe X s (16^i) (16^j-1)
        (C * Widths.cost (16^i) (Fintype.card I - 1) (16^j-1))) :
    ∃ D : ℕ → ℕ → Box F X,
      (∀ q e, Preserves T q e (D q e) ∧ ∀ i,
        ((D q e).letters i).card ^ 2 ≤ budget (Fintype.card I - 1) (Fintype.card J)
          (C * Widths.constant (Fintype.card I - 1)) q e) ∧
      ∀ q e r f, q ≤ r → e ≤ f → Compatible (D q e) (D r f) ∧
        ∀ (E : Type) [Field E] (g : F →+* E), Compatible ((D q e).toField g) ((D r f).toField g) := by
  apply joint_nesting T hn
  apply protected_of_profiles T hn
  intro _ i j hji U s
  obtain ⟨W, size, van⟩ := profileBound_of_finiteProbe U (probes i j hji s)
  refine ⟨W, size.trans ?_, van⟩
  simpa only [weight, mul_assoc, mul_left_comm, mul_comm] using
    Nat.mul_le_mul_left C (Widths.cost_le_weight hn (Fintype.card J) hji)

/-- A common integral scale for both directions of Theorem 25. -/
def fourScale (s q e : ℕ) := s * q^3 * (Nat.sqrt (1 + min e q) + 1)

theorem four_budget {b s q e : ℕ} (h : b^2 ≤ budget 3 s C q e) :
    b ≤ 4^8 * C * fourScale s q e := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  apply h.trans
  change 16^8 * (C*s)^2 * q^6 * (1 + min e q) ≤ _
  apply (Nat.mul_le_mul_left _ (Nat.lt_succ_sqrt' (1 + min e q)).le).trans_eq
  rw [Nat.succ_eq_add_one, fourScale]
  ring

#check nested_of_finiteProbe
#print axioms nested_of_finiteProbe
#check four_budget
#print axioms four_budget
end SliceCore.Block.Rectangular.Slack
