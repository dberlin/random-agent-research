module

public import Lemma4Finite
public import Lemma4Numerics

/-! Lemma 4: exact cardinality, conditional product law and live prices.
Both the total-price fraction and the entire exposure cutoff sequence
are fixed before the balance constant and the exceptional exponent. -/

@[expose] public section
namespace SelectiveLookup
open Finset Real Filter Thin
open scoped Classical BigOperators
noncomputable section

/-- The choice of positions after exposure is deterministic given the leaf.
`Thin.disintegrate` also holds on exceptional transcripts. -/
theorem lemma4 (α : ℝ) (ha : 0 < α) (ha1 : α < 1) :
    ∃ γ : ℝ, 0 < γ ∧ ∃ cutoff : ℕ → ℕ, ∀ c : ℝ, 0 < c → ∀ K : ℝ, 0 < K →
      ∀ᶠ b : ℕ in atTop, ∀ B k : ℕ, c * (2 : ℝ)^b / b ≤ B → ((2 : ℝ)^b)^α ≤ k →
      4*k ≤ B → let r := cutoff b
      r < b ∧ ∀ {d : ℕ} (C : Circuit b B d) (v : PinIx C → ℝ),
        (∀ e, 0 ≤ v e) → ∑ e, v e ≤ γ * B * b →
        let F := Thin.free (priceStrategy (wireKills C) v) r k
        FreeConsistent F ∧
        (∀ u : (Word b → Bool) → Addr b B → ℝ,
          (𝔼 X, 𝔼 g, u g X) = 𝔼 X, 𝔼 g, ∑ Y, drawMass (rowLaw (F X) X) Y * u g Y) ∧
        ((univ.filter fun X => ¬ Successful C v r k X).card : ℝ) / Fintype.card (Addr b B) ≤
          exp (-K * ((2 : ℝ)^b)^α) := by
  obtain ⟨γ,hg,cutoff,hn⟩ := lemma4_numerics α ha ha1
  refine ⟨γ,hg,cutoff,?_⟩
  intro c hc K hK
  filter_upwards [hn c hc K hK] with b hb
  intro B k hB hlo hhi
  obtain ⟨t,hr,ht,hs,he⟩ := hb B k hB hlo
  refine ⟨hr,?_⟩
  intro d C v hv hp
  refine ⟨Thin.consistent _ _ _,Thin.disintegrate _ _ _,?_⟩
  refine (Thin.finite C v hv hr ht hhi hs).trans (le_trans ?_ he)
  exact add_le_add (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hp) (by positivity)) le_rfl

end
end SelectiveLookup

#print axioms SelectiveLookup.Thin.exact_rows
#print axioms SelectiveLookup.Thin.product_law
#print axioms SelectiveLookup.Thin.disintegrate
#print axioms SelectiveLookup.Thin.finite
#print axioms SelectiveLookup.lemma4
