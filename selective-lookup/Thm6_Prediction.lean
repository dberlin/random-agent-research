module

public import Theorem6
public import Thm6_PredictionDomains
public import Thm6_Strict

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup
open Finset Filter
open scoped Classical
noncomputable section
namespace Thm6

/-- The list contains only full prediction functions. Every domain is free. -/
def Predicts {b B : ℕ} (C : Circuit b B 6) (free : Finset (Fin B × Fin b))
    (pin : Fin B → Word b) (h : ℕ) (P : Finset ((Fin B → Word b) → Bool))
    (δ : ℝ) (Y : Word b → Bool) : Prop :=
  Selects C free pin h (univ ×ˢ P) δ Y

/-- The same constant pays for lists of pairs and lists of functions. -/
theorem prediction_cost {α δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) (hd : δ ≤ 1/2) :
    ∃ K : ℝ, ∀ (b B : ℕ) (C : Circuit b B 6) (free : Finset (Fin B × Fin b))
      (pin : Fin B → Word b) (h : ℕ) (t : ℝ), 0 ≤ t → t ≤ 2 * δ^2 → Separated C free pin h t →
      (∀ L, α * 2^2^b ≤ ((univ.filter fun Y => Selects C free pin h L δ Y).card : ℝ) →
        2^b * Real.log 2 - K ≤ Real.log L.card) ∧
      ∀ P, α * 2^2^b ≤ ((univ.filter fun Y => Predicts C free pin h P δ Y).card : ℝ) →
        2^b * Real.log 2 - K - Real.log (domains C free pin h).card ≤ Real.log P.card := by
  obtain ⟨K,hK⟩ := theorem6Budget α δ hα hδ hd
  obtain ⟨J,hJ⟩ := prediction_budget hα hδ hd
  refine ⟨max K J,?_⟩
  intro b B C free pin h t ht ht' hs
  constructor
  · intro L hL
    exact (sub_le_sub_left (le_max_left K J) _).trans (hK b B C free pin h t ht ht' hs L hL)
  · intro P hP
    have hlist := hJ b B C free pin h t ht ht' hs (univ ×ˢ P) hP
    have heq : ((univ : Finset (Finset (Fin B → Word b))) ×ˢ P).image Prod.snd = P := by
      ext f
      simp
    rw [heq] at hlist
    exact (sub_le_sub_right (sub_le_sub_left (le_max_right K J) _) _).trans hlist

private lemma tau_small {Bk ck δ : ℝ} (hB : 0 < Bk) (hc : 0 < ck) (hd : 0 < δ) :
    ∀ᶠ b : ℕ in atTop, ∀ a h, x0 2 b + Bk * ell 2 b ≤ dStar 2 b a h →
      tau 2 b a h ck ≤ 2 * δ^2 := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (-Real.logb 2 (2 * δ^2) / (ck * Bk)))] with b hb
  intro a h hh
  have hle := (div_le_iff₀ (mul_pos hc hB)).mp hb
  rw [show ell 2 b = (b : ℝ) from rfl] at hh
  apply le_trans _ (Real.rpow_logb two_pos (by norm_num) (by positivity : 0 < 2 * δ^2)).le
  apply Real.rpow_le_rpow_of_exponent_le one_le_two
  linarith only [hle,mul_le_mul_of_nonneg_left hh hc.le]

end Thm6
open Thm6

/-- Theorem 6 at simultaneous pruning. Choose one circuit family *before*
fixing the agreement, successful fraction, sampling scale or probe allowance.
Only the constant loss depends on the agreement and successful fraction;
the sublinear domain loss is uniform in the sample, free bits, pins and list. -/
theorem theorem6Prediction (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ Bk > (0 : ℝ), ∃ ck > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ b₀ : ℕ,
    ∃ C : ∀ b ≥ b₀, ∀ B : ℕ, (B : ℝ) ≤ C₀ * 2^b / b → Circuit b B 6,
      (∀ b (hb : b₀ ≤ b) (B : ℕ) (hB : (B : ℝ) ≤ C₀ * 2^b / b),
        Shape 2 (C b hb B hB) ∧ (totalWires (C b hb B hB) : ℝ) ≤ Cw * 2^b ∧
        TwoFunctions (C b hb B hB)) ∧
      ∀ α δ : ℝ, 0 < α → 0 < δ → δ ≤ 1/2 → ∃ K : ℝ,
      ∀ β Ch : ℝ, 0 ≤ β → β < 1/2 → 0 < Ch → ∃ c > (0 : ℝ),
      (domainLoss (1+Cw) Ch =o[atTop] (fun b : ℕ => (2 : ℝ)^b)) ∧
      ∀ᶠ b : ℕ in atTop, ∀ (hb : b₀ ≤ b) (B : ℕ) (hB : (B : ℝ) ≤ C₀ * 2^b / b),
      ∀ r : ℕ, 20 * Real.logb 2 b ≤ r → (r : ℝ) ≤ b / 32 →
      ∀ (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b) (h : ℕ),
        free.card = ⌊(1 - 2 * β) * 2^(b-r)⌋₊ * (b / 8) →
        (h : ℝ) ≤ Ch * 2^(b-r) * Real.logb 2 b / (b : ℝ)^4 →
        let A := C b hb B hB
        let t := tau 2 b free.card h ck
        free.card < capH b ∧ (d1 2 b : ℝ) < free.card - 2 * (h : ℝ) ∧
        x0 2 b + Bk * ell 2 b ≤ dStar 2 b free.card h ∧ Separated A free pin h t ∧
        t ≤ (2 : ℝ)^(-(c * (Real.sqrt (2^b) * (b : ℝ)^(0.475 : ℝ)))) ∧ t ≤ 2 * δ^2 ∧
        Real.log (domains A free pin h).card ≤ domainLoss (1+Cw) Ch b ∧
        (∀ L, α * 2^2^b ≤ ((univ.filter fun Y => Selects A free pin h L δ Y).card : ℝ) →
          2^b * Real.log 2 - K ≤ Real.log L.card) ∧
        ∀ P, α * 2^2^b ≤ ((univ.filter fun Y => Predicts A free pin h P δ Y).card : ℝ) →
          2^b * Real.log 2 - K - domainLoss (1+Cw) Ch b ≤ Real.log P.card := by
  obtain ⟨Bk,hBk,ck,hck,Cw,hw,b₀,hN⟩ := theorem6.1 2 le_rfl C₀ hC₀
  refine ⟨Bk,hBk,ck,hck,Cw,hw,b₀,fun b hb B hB => (hN b hb B hB).choose,?_,?_⟩
  · intro b hb B hB
    obtain ⟨hs,hsize,ht,-⟩ := (hN b hb B hB).choose_spec
    exact ⟨hs,hsize,ht⟩
  intro α δ hα hδ hd
  obtain ⟨K,hK⟩ := prediction_cost hα hδ hd
  refine ⟨K,?_⟩
  intro β Ch hβ hβ' hCh
  obtain ⟨c,hc,N,hscope⟩ := theorem6Scope Bk hBk ck hck β hβ hβ' Ch hCh
  obtain ⟨M,hstrict⟩ := theorem6ScopeStrict β Ch hβ hβ' hCh
  refine ⟨c,hc,domainLoss_small (by positivity) hCh,?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_ge_atTop N,eventually_ge_atTop M,
    Thm6.tau_small hBk hck hδ] with b hb1 hn hm hsmall
  intro hb B hB r hr hr' free pin h ha hh
  obtain ⟨hs,hsize,ht,hsep⟩ := (hN b hb B hB).choose_spec
  obtain ⟨hcap,hslack⟩ := hstrict b hm r hr hr' free.card h ha hh
  obtain ⟨-,-,hp,hx,hbias⟩ := hscope b hn r hr hr' free.card h ha hh
  have hse := hsep free pin h hp hx
  have hτ := hsmall free.card h hx
  have hloss := domains_loss_wires hb1 _ hs ht free pin hw hCh hsize hh
  obtain ⟨hpair,hpred⟩ := hK b B _ free pin h _ (Real.rpow_pos_of_pos two_pos _).le hτ hse
  exact ⟨hcap,hslack,hx,hse,hbias,hτ,hloss,hpair,fun P hP =>
    (sub_le_sub_left hloss _).trans (hpred P hP)⟩

#print axioms Thm6.prediction_cost
#print axioms theorem6Prediction
end
end SelectiveLookup
