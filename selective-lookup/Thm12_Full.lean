module

public import Thm12_FullLoss
public import Thm12_Main

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup
open Finset Filter Real
open scoped Classical
noncomputable section
namespace Thm12

variable {b B : ℕ} {lam Δ A Cw : ℝ}

/-- The finite list inequality when only full predictions are counted. -/
theorem fullCost (hl : 0 < lam) (hc : 0 < Cw) (hb : 2 ≤ (b : ℝ))
    (ha : lam ≤ A) (hu : A ≤ b / (2 * logb 2 b))
    (C : Circuit b B 5) (hs : Shape C) (ht : TwoFunctions C)
    (hw : (totalWires C : ℝ) ≤ Cw * 2^b * numScales lam A)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h t₀ : ℕ)
    (hok : ProbeOK lam Δ b free.card h) (τ : ℝ) (hτ : 0 ≤ τ) (hτ1 : τ < 1)
    (hsep : Separated C free pin h t₀ τ)
    (P : Finset ((Fin B → Word b) → Bool)) (α δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hδ : τ < 4 * δ^2)
    (hn : α * 2^2^b ≤ ((univ.filter fun Y => Predicts C free pin h P δ Y).card : ℝ)) :
    α * 2^2^b / ballSize b t₀ * ((4 * δ^2 - τ) / (1 - τ)) / (2 : ℝ)^fullLoss lam Cw b ≤
      P.card := by
  have hp := hn.trans (Nat.cast_le.mpr (predicts_count C hs free pin h P δ))
  have hcst := theorem12Cost b B C free pin h t₀ τ hτ hτ1 hsep _ α δ hd hd' hδ hp
  rw [card_product,Nat.cast_mul] at hcst
  rw [div_le_iff₀ (by positivity),mul_comm (P.card : ℝ)]
  exact hcst.trans (mul_le_mul_of_nonneg_right
    (fullDomains_loss hl hc hb ha hu C hs ht hw free pin h hok) (by positivity))

private lemma bias_small {c δ : ℝ} (hc : 0 < c) (hd : 0 < δ) (hΔ : 0 < Δ) :
    ∀ᶠ b : ℕ in atTop, ∀ a h, ProbeOK lam Δ b a h →
      (2 : ℝ)^(-(c * pStar lam b a h)) ≤ 2*δ^2 := by
  let K := -logb 2 (2*δ^2) / c
  filter_upwards [eventually_atTop.mpr (ev_rpow_le_two_pow 0 K (1/2) (by norm_num))]
    with b hb
  intro a h hok
  have hroot : K ≤ Real.sqrt ((2 : ℝ)^b) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, mul_comm]
    simpa using hb
  have hstar : K ≤ pStar lam b a h := hroot.trans ((le_mul_of_one_le_left
    (Real.sqrt_nonneg _) (by linarith [sqrt2_pos] : 1 ≤ Real.sqrt 2 + Δ)).trans
      (max_le_iff.mp hok).2)
  have hle := (div_le_iff₀ hc).mp hstar
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by linarith : -(c * pStar lam b a h) ≤ logb 2 (2*δ^2))).trans_eq
      (Real.rpow_logb two_pos (by norm_num) (by positivity))

end Thm12
open Thm12

/-- One circuit works for all admissible restrictions and probe budgets. Even
with domains free of charge, every successful list has `2^(M-o(M))` predictions. -/
theorem theorem12Full (lam Δ P0 C₀ : ℝ) (hl : 0 < lam) (hΔ : 0 < Δ)
    (hP : lam/2 < P0) (hC₀ : 0 < C₀) :
    ∃ c > (0 : ℝ), ∃ Cw > (0 : ℝ), ∀ α δ ε : ℝ, 0 < α → 0 < δ → δ ≤ 1/2 → 0 < ε →
      ∀ᶠ b : ℕ in atTop, fullLoss lam Cw b ≤ ε / 2 * 2^b ∧
      ∀ A : ℝ, lam ≤ A → A ≤ b / (2 * logb 2 b) → ∀ B : ℕ, (B : ℝ) ≤ C₀ * 2^b / b →
      ∃ C : Circuit b B 5, Shape C ∧ (totalWires C : ℝ) ≤ Cw * 2^b * numScales lam A ∧
        LinearInTable C ∧ QuadraticInAddr C ∧ TwoFunctions C ∧
        ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ),
          (2 : ℝ)^b / (b : ℝ)^A ≤ free.card → ProbeOK lam Δ b free.card h →
          let τ := (2 : ℝ)^(-(c * pStar lam b free.card h))
          Separated C free pin h (tZero P0 b) τ ∧ τ ≤ 2*δ^2 ∧
          ∀ P : Finset ((Fin B → Word b) → Bool),
            α * 2^2^b ≤ ((univ.filter fun Y => Predicts C free pin h P δ Y).card : ℝ) →
            α * 2^2^b / ballSize b (tZero P0 b) * ((4*δ^2-τ)/(1-τ)) /
              (2 : ℝ)^fullLoss lam Cw b ≤ P.card ∧
            (2 : ℝ)^((1-ε)*2^b) ≤ P.card := by
  obtain ⟨c,hc,Cw,hw,N,hN⟩ := main_of_core coreExistence lam Δ P0 C₀ hl hΔ hP hC₀
  refine ⟨c,hc,Cw,hw,?_⟩
  intro α δ ε hα hd hd' he
  have he' : 0 < ε/2 := by positivity
  obtain ⟨M,hM⟩ := theorem12Budget α δ P0 (ε/2) hα hd hd' (by linarith) he'
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop M,eventually_ge_atTop 2,
    fullLoss_sublinear (Cw := Cw) hl he',bias_small (lam := lam) hc hd hΔ]
    with b hn hm hb hloss hsmall
  refine ⟨hloss,?_⟩
  intro A ha hu B hB
  obtain ⟨C,hs,hwc,hlin,hq,ht,hsep⟩ := hN b hn A ha hu B hB
  refine ⟨C,hs,hwc,hlin,hq,ht,?_⟩
  intro free pin h hf hok
  have hb' : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have hτ := hsmall _ _ hok
  have hsep' := hsep free pin h hf hok
  refine ⟨hsep',hτ,?_⟩
  intro P hp
  refine ⟨fullCost hl hw hb' ha hu C hs ht hwc free pin h _ hok _ (by positivity)
    (by nlinarith) hsep' P α δ hd hd' (by nlinarith) hp,?_⟩
  have hdct := fullDomains_loss hl hw hb' ha hu C hs ht hwc free pin h hok
  have hcount := hp.trans (Nat.cast_le.mpr (predicts_count C hs free pin h P δ))
  have hbig := hM b hm B C free pin h _ (by positivity) hτ hsep' _ hcount
  rw [card_product,Nat.cast_mul] at hbig
  rw [← mul_le_mul_iff_right₀ (by positivity : 0 < (2 : ℝ)^fullLoss lam Cw b),
    ← Real.rpow_add two_pos]
  exact (Real.rpow_le_rpow_of_exponent_le one_le_two
    (by linarith only [hloss] : fullLoss lam Cw b + (1-ε)*2^b ≤ (1-ε/2)*2^b)).trans
    (hbig.trans (mul_le_mul_of_nonneg_right hdct (by positivity)))

#print axioms Thm12.fullCost
#print axioms theorem12Full
end
end SelectiveLookup
