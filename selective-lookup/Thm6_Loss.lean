module

public import Thm6_LossDomains
public import Thm6_LossQuarter

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6

open Finset Filter
open scoped Classical

noncomputable section

/-- A uniform allowance for recording the path domain, in nats. -/
def domainLoss (Cg Ch : ℝ) (b : ℕ) : ℝ :=
  Ch * (4 * Cg + Real.log 2) * 2 ^ b / (b : ℝ)

theorem domainLoss_small {Cg Ch : ℝ} (hg : 0 < Cg) (hc : 0 < Ch) :
    domainLoss Cg Ch =o[atTop] (fun b : ℕ => (2 : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (Ch * (4 * Cg + Real.log 2) / ε))] with b hb hh
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hl := Real.log_pos one_lt_two
  unfold domainLoss
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), div_le_iff₀ hb']
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp hh)
    (show (0 : ℝ) ≤ 2 ^ b by positivity)]

/-- The bound is uniform even without the restrictions on `r` and `a`. -/
theorem domains_scope_bound {b B r h : ℕ} (hb : 1 ≤ b) (C : Circuit b B 6)
    (ht : TwoFunctions C) (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    {Cg Ch : ℝ} (hg : 0 < Cg) (hc : 0 < Ch) (hgate : (gateCount C : ℝ) ≤ Cg * 2 ^ b)
    (hh : (h : ℝ) ≤ Ch * 2 ^ (b - r) * Real.logb 2 b / (b : ℝ) ^ 4) :
    Real.log (domains C free pin h).card ≤ domainLoss Cg Ch b := by
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb' : (0 : ℝ) < b := by linarith
  have hlog : Real.logb 2 b ≤ b := by
    have hbM : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
    have h' := Real.logb_le_logb_of_le one_lt_two hb' hbM
    rwa [← Real.rpow_natCast, Real.logb_rpow two_pos (by norm_num)] at h'
  have hprobe : (h : ℝ) * (b : ℝ) ^ 2 ≤ Ch * 2 ^ b := by
    rw [le_div_iff₀ (by positivity)] at hh
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < (b : ℝ) ^ 2 by positivity)
    calc
      _ = (h : ℝ) * (b : ℝ) ^ 4 := by ring
      _ ≤ _ := hh
      _ ≤ Ch * 2 ^ (b - r) * (b : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left (hlog.trans (by nlinarith)) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ one_le_two (Nat.sub_le b r)) hc.le) (by positivity)
  have hgate' : Real.log (4 * (gateCount C : ℝ) + 1) ≤ (4 * Cg + Real.log 2) * b := by
    have hM : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
    have hgl := Real.log_le_log (by positivity)
      (show 4 * (gateCount C : ℝ) + 1 ≤ (4 * Cg + 1) * 2 ^ b by linarith)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hgl
    nlinarith [Real.log_le_sub_one_of_pos (show 0 < 4 * Cg + 1 by positivity)]
  refine (domains_log_le C ht free pin h).trans
    ((mul_le_mul_of_nonneg_left hgate' (Nat.cast_nonneg h)).trans ?_)
  unfold domainLoss
  rw [le_div_iff₀ hb']
  have hl := Real.log_pos one_lt_two
  linarith only [mul_le_mul_of_nonneg_right hprobe (show 0 ≤ 4 * Cg + Real.log 2 by positivity)]

/-- Transfer the path budget to the number of distinct full prediction functions. -/
theorem prediction_budget {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ∃ K : ℝ, ∀ (b B : ℕ) (C : Circuit b B 6) (free : Finset (Fin B × Fin b))
      (pin : Fin B → Word b) (h : ℕ) (t : ℝ), 0 ≤ t → t ≤ 2 * δ ^ 2 → Separated C free pin h t →
      ∀ L, α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h L δ Y).card : ℝ) →
        2 ^ b * Real.log 2 - K - Real.log (domains C free pin h).card ≤ Real.log (L.image Prod.snd).card := by
  obtain ⟨K, hK⟩ := theorem6Budget α δ hα hδ hd
  refine ⟨K, ?_⟩
  intro b B C free pin h t ht ht' hs L hsel
  let D := domains C free pin h
  let F := L.image Prod.snd
  have sub : (univ.filter fun Y => Selects C free pin h L δ Y) ⊆
      (univ.filter fun Y => Selects C free pin h (D ×ˢ F) δ Y) := by
    intro Y hY
    exact mem_filter.mpr ⟨mem_univ _, selects_projection C free pin h L δ Y (mem_filter.mp hY).2⟩
  have he := hK b B C free pin h t ht ht' hs (D ×ˢ F) (hsel.trans (Nat.cast_le.mpr (card_le_card sub)))
  rw [card_product, Nat.cast_mul] at he
  have hD : (1 : ℝ) ≤ D.card := by exact_mod_cast (domains_nonempty C free pin h).card_pos
  change _ - Real.log (D.card : ℝ) ≤ Real.log (F.card : ℝ)
  rcases Nat.eq_zero_or_pos F.card with hz | hp
  · rw [hz, Nat.cast_zero, mul_zero] at he
    rw [hz, Nat.cast_zero]
    linarith [Real.log_nonneg hD]
  · rw [Real.log_mul (by linarith) (by positivity)] at he
    linarith

private theorem scope_bias_small {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, (2 : ℝ) ^ (-(c * (Real.sqrt (2 ^ b) * (b : ℝ) ^ (0.475 : ℝ)))) ≤ 2 * δ ^ 2 := by
  obtain ⟨N, hN⟩ := ev_pow 1 (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (-Real.logb 2 (2 * δ ^ 2) / c))] with b hb hn hh
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hroot : (b : ℝ) ≤ Real.sqrt (2 ^ b) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm (b : ℝ)]
    have hn' := hN b hn
    rw [one_mul] at hn'
    exact (le_self_pow₀ hb1 (show 3 ≠ 0 by decide)).trans hn'
  have hp := Real.one_le_rpow hb1 (show (0 : ℝ) ≤ 0.475 by norm_num)
  have hle := hroot.trans (le_mul_of_one_le_right (Real.sqrt_nonneg _) hp)
  calc
    _ ≤ (2 : ℝ) ^ Real.logb 2 (2 * δ ^ 2) := by
      apply Real.rpow_le_rpow_of_exponent_le one_le_two
      linarith [mul_le_mul_of_nonneg_left hle hc.le, (div_le_iff₀ hc).mp hh]
    _ = _ := Real.rpow_logb two_pos (by norm_num) (by positivity)

/-- At the exact pruning scales of Theorem 6, losing the domain labels still
leaves a lower bound of `M log 2 - K - o(M)` on the log number of functions. -/
theorem scope_predictions {Bk ck β Ch Cg α δ : ℝ} (hB : 0 < Bk) (hc : 0 < ck)
    (hβ : 0 ≤ β) (hβ' : β < 1 / 2) (hhc : 0 < Ch) (hg : 0 < Cg)
    (hα : 0 < α) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) :
    ∃ K : ℝ, ∃ loss : ℕ → ℝ, loss =o[atTop] (fun b : ℕ => (2 : ℝ) ^ b) ∧
      ∀ᶠ b : ℕ in atTop, ∀ r : ℕ, 20 * Real.logb 2 b ≤ r → (r : ℝ) ≤ b / 32 →
        ∀ (B : ℕ) (C : Circuit b B 6), TwoFunctions C → (gateCount C : ℝ) ≤ Cg * 2 ^ b →
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ),
          free.card = ⌊(1 - 2 * β) * 2 ^ (b - r)⌋₊ * (b / 8) →
          (h : ℝ) ≤ Ch * 2 ^ (b - r) * Real.logb 2 b / (b : ℝ) ^ 4 →
          (2 * ((2 : ℝ) * h) ≤ mOf b free.card → x0 2 b + Bk * ell 2 b ≤ dStar 2 b free.card h →
            Separated C free pin h (tau 2 b free.card h ck)) →
          Real.log (domains C free pin h).card ≤ loss b ∧
          ∀ L, α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h L δ Y).card : ℝ) →
            2 ^ b * Real.log 2 - K - loss b ≤ Real.log (L.image Prod.snd).card := by
  obtain ⟨K, hK⟩ := prediction_budget hα hδ hd
  obtain ⟨c, hcp, N, hN⟩ := theorem6Scope Bk hB ck hc β hβ hβ' Ch hhc
  refine ⟨K, _, domainLoss_small hg hhc, ?_⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop N, scope_bias_small hcp hδ] with b hb hn ht
  intro r hr hr' B C htwo hgate free pin h ha hh hs
  obtain ⟨-, -, hm, hx, ht'⟩ := hN b hn r hr hr' free.card h ha hh
  have hl := domains_scope_bound hb C htwo free pin hg hhc hgate hh
  refine ⟨hl, fun L hsel => (sub_le_sub_left hl _).trans ?_⟩
  exact hK b B C free pin h _ (Real.rpow_pos_of_pos two_pos _).le (ht'.trans ht) (hs hm hx) L hsel

#print axioms domainLoss_small
#print axioms domains_scope_bound
#print axioms prediction_budget
#print axioms scope_predictions

end
end SelectiveLookup.Thm6
