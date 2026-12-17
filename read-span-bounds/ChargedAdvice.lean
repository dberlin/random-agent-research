import ChargeCost
import ChargeLayers
import SpanAsymptotics
import SpanScale

/-! Charged-coordinate bound. Fixing the complement of the *whole* charged
set after deleting the ambient exceptional set avoids recording any advice,
any path multiplicities, or the individual charged read counts. -/
noncomputable section
namespace Discovery
open GrowingBudget Real Finset Filter

/-- The charged tests may be separated by arbitrarily many uncharged tests.
Only one consistent accepting path per marked input is required. -/
theorem charged_tradeoff {K α : ℝ} (hK : 1 ≤ K) (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∀ {n N T : ℕ} (e : Fin n ↪ Fin m) (P : Program m N) (G : Finset (Input m)),
      α*m ≤ n → (T:ℝ) ≤ K*m → G.Nonempty →
      (∀ x ∈ G, ByCharge P e T x) →
      (∀ x, ByCharge P e T x → ∀ p : ℕ, p.Prime → p ≤ 2^((m+1)/6) → ¬p ∣ value x) →
      c*m ≤ chargeCost N G := by
  let L := 1+K/α
  have hk : 1 ≤ L := le_add_of_nonneg_right (div_nonneg (by linarith) ha.le)
  obtain ⟨γ,hg,hsc⟩ := span_scale hk ha
  let δ := rate L α γ
  have hd : 0 < δ := rate_pos hk ha hg
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [hsc,charge_room hK ha hd] with m hm hroom n N T e P G hn ht hne hc hs
  obtain ⟨h1,h2,h3⟩ := hroom
  have hnm : n ≤ m := by simpa using Fintype.card_le_of_embedding e
  obtain ⟨q,hq,hγ,hmap⟩ := hm n hn hnm
  have hr : 0 < segments L := by unfold segments; positivity
  obtain ⟨Q,hQ,hcut⟩ := layer e P hr (charge_width hK ha hn ht)
  apply charge_cost_lower G hne (Nat.zero_lt_of_lt P.source.isLt) hd (h3 T ht)
  intro hsize
  exact cut_bound hk e Q G (fun x hx => hcut x (hc x hx)) hn (h2.trans_le hn)
    (fun x hx => hs x (hQ x hx)) hsize rfl h1 q hq hγ hmap

/-- Theorem 3, even without local certificates or a lower bound on the
probability of selecting the witness. The extra terms are nonnegative. -/
theorem charged_advice {K α : ℝ} (hK : 1 ≤ K) (ha : 0 < α) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ m : ℕ in atTop,
      ∀ {n N T : ℕ} (e : Fin n ↪ Fin m) (P : Program m N) (G : Finset (Input m)),
      α*m ≤ n → (T:ℝ) ≤ K*m → G.Nonempty →
      (∀ x ∈ G, ByCharge P e T x) →
      (∀ x, ByCharge P e T x → ∀ p : ℕ, p.Prime → p ≤ 2^((m+1)/6) → ¬p ∣ value x) →
      ∀ (b : ℕ) (η C : ℝ), 0 < η → η ≤ 1 → 0 ≤ C →
      c*m ≤ (1+C)*(logb 2 N + b + logb 2 (1/η) + logb 2 ((2:ℝ)^m/G.card)) := by
  obtain ⟨c,hc,h⟩ := charged_tradeoff hK ha
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with m hw n N T e P G hn ht hne hp hs b η C hη hη' hC
  exact charge_advice G hη hη' hC hc (hw e P G hn ht hne hp hs)

#print axioms charged_tradeoff
#print axioms charged_advice
end Discovery
