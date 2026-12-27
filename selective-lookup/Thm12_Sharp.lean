module

public import Thm12_SharpBounds
public import Thm12_Main
public import Thm12_Budget
public import Thm12_Converse
public import Thm12_PowerRange

/-! # Theorem 12: the two-sided wire price for a varying restriction threshold -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup
open Finset Filter Real
open scoped Classical
noncomputable section
namespace Thm12

variable {b B q : ℕ} {lam Δ P0 η α δ ε c T L U : ℝ}

/-- The required description count for a fraction `α` of successful tables. -/
def ListFloor (C : Circuit b B 5) (F : Finset (Fin B × Fin b)) (X : Addr b B) (h : ℕ)
    (α δ ε : ℝ) : Prop :=
  ∀ P : Finset (Finset (Addr b B) × (Addr b B → Bool)),
    α * 2^2^b ≤ ((univ.filter fun Y => Selects C F X h P δ Y).card : ℝ) →
    (2 : ℝ)^((1-ε)*2^b) ≤ P.card

/-- At free-coordinate threshold `T`, a single circuit of total cost at most `U`
forces near-full descriptions on every restriction. Every circuit of charged
cost at most `L` admits an exact shared list on some such restriction. Both
sides obey the same output-cost proviso and the same gate-order bound. -/
structure SharpPrice (lam Δ P0 η α δ ε c T L U : ℝ) (q b B : ℕ) : Prop where
  quarter : ∀ a h : ℕ, T ≤ a → 4 * h ≤ mOf lam b a →
    ProbeOK lam Δ b a h ∧ (2 : ℝ)^(-(c * pStar lam b a h)) ≤ min ε (2 * δ^2)
  upper : ∃ C : Circuit b B 5, Shape C ∧ C.GroupOrderLe q ∧ C.outputCost ≤ (1-η) * 2^b * log 2 ∧
    C.wires ≤ totalWires C ∧ (totalWires C : ℝ) ≤ U ∧
    LinearInTable C ∧ QuadraticInAddr C ∧ TwoFunctions C ∧
    ∀ (F : Finset (Fin B × Fin b)) (X : Addr b B) (h : ℕ), T ≤ F.card → 4 * h ≤ mOf lam b F.card →
      Separated C F X h (tZero P0 b) ((2 : ℝ)^(-(c * pStar lam b F.card h))) ∧
      ListFloor C F X h α δ ε
  lower : ∀ C : Circuit b B 5, C.WF → C.GroupOrderLe q → C.outputCost ≤ (1-η) * 2^b * log 2 →
    (C.wires : ℝ) ≤ L → ∃ (F : Finset (Fin B × Fin b)) (X : Addr b B)
      (P : Finset (Finset (Addr b B) × (Addr b B → Bool))),
      T ≤ F.card ∧ ProbeOK lam Δ b F.card (mOf lam b F.card / 4) ∧
      (P.card : ℝ) ≤ (2 : ℝ)^((1-η/2)*2^b) ∧ ∀ Y, Selects C F X (mOf lam b F.card / 4) P (1/2) Y

/-- In particular, even requiring the list lower bound only at the *exact*
quarter allowance forces charged wire cost strictly above `L`. -/
theorem SharpPrice.necessary (hp : SharpPrice lam Δ P0 η α δ ε c T L U q b B)
    (hα : α ≤ 1) (hδ : δ ≤ 1/2) (he : ε < η/2) (C : Circuit b B 5) (hC : C.WF)
    (hg : C.GroupOrderLe q) (hout : C.outputCost ≤ (1-η) * 2^b * log 2)
    (hforce : ∀ (F : Finset (Fin B × Fin b)) (X : Addr b B), T ≤ (F.card : ℝ) →
      ListFloor C F X (mOf lam b F.card / 4) α δ ε) :
    L < (C.wires : ℝ) := by
  by_contra! hw
  obtain ⟨F,X,P,hf,_,hs,hsel⟩ := hp.lower C hC hg hout hw
  have hsel' (Y : Word b → Bool) : Selects C F X (mOf lam b F.card / 4) P δ Y := by
    obtain ⟨t,hv,ht,hm,ha⟩ := hsel Y
    exact ⟨t,hv,ht,hm,(mul_le_mul_of_nonneg_right (by linarith : 1/2 + δ ≤ 1/2 + 1/2)
      (by positivity)).trans ha⟩
  have hcard : Fintype.card (Word b → Bool) = 2 ^ 2 ^ b := by
    rw [Fintype.card_fun]; simp [Word]
  have hbig := hforce F X hf P (by
    rw [filter_true_of_mem (fun Y _ => hsel' Y),card_univ,hcard]
    push_cast
    exact mul_le_of_le_one_left (by positivity) hα)
  exact (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (mul_lt_mul_of_pos_right
    (sub_lt_sub_left he 1) (by positivity : (0 : ℝ) < 2^b))).not_ge (hbig.trans hs)

lemma SharpPrice.mono (hp : SharpPrice lam Δ P0 η α δ ε c T L U q b B) {L' U' : ℝ}
    (hl : L' ≤ L) (hu : U ≤ U') : SharpPrice lam Δ P0 η α δ ε c T L' U' q b B := by
  obtain ⟨C,hs,hg,ho,hw,ht,hrest⟩ := hp.upper
  exact ⟨hp.quarter,⟨C,hs,hg,ho,hw,ht.trans hu,hrest⟩,
    fun D hd hq hL hW => hp.lower D hd hq hL (hW.trans hl)⟩

end Thm12
open Thm12

/-- **Sharp wire price, uniformly in `A`.** The bias and upper-cost constants
are chosen before the output reserve and the lower balance bound. All three
constants precede the agreement parameters, the error and the varying `A`. -/
theorem theorem12Sharp (lam Δ P0 C₀ : ℝ) (hl : 0 < lam) (hd : 0 < Δ)
    (hP : lam/2 < P0) (hC₀ : 0 < C₀) :
    ∃ c > (0 : ℝ), ∃ Cw > (0 : ℝ), ∀ η c₀ : ℝ, 0 < η → η < 1 → 0 < c₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ cw > (0 : ℝ), ∀ α δ ε : ℝ, 0 < α → 0 < δ → δ ≤ 1/2 → 0 < ε →
    ∀ᶠ b : ℕ in atTop, ∀ A : ℝ, lam ≤ A → A ≤ b / (2 * logb 2 b) →
      4 * (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ (2 : ℝ)^b / (b : ℝ)^A →
      ∀ B : ℕ, c₀ * 2^b / b ≤ B → (B : ℝ) ≤ C₀ * 2^b / b →
      SharpPrice lam Δ P0 η α δ ε c ((2 : ℝ)^b / (b : ℝ)^A)
        (cw * 2^b * numScales lam A) (Cw * 2^b * numScales lam A) q b B := by
  obtain ⟨c,hc,Cw,hw,N,hN⟩ := main_of_core coreExistence lam Δ P0 C₀ hl hd hP hC₀
  refine ⟨c,hc,Cw,hw,?_⟩
  intro η c₀ hη hη' hc₀ q hq
  obtain ⟨cw,hw',K,hK⟩ := theorem12Converse lam Δ η c₀ hl hd hη hη' hc₀ q hq
  refine ⟨cw,hw',?_⟩
  intro α δ ε hα hδ hδ' he
  obtain ⟨M,hM⟩ := theorem12Budget α δ P0 ε hα hδ hδ' (by linarith) he
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop K,eventually_ge_atTop M,
    quarter_regime hl hd hc (by positivity : 0 < min ε (2*δ^2)),symmetric_budget hl hw hη']
    with b hn hk hm hquarter hout
  intro A ha hu hmin B hlo hhi
  have hqtr := hquarter A ha hmin
  obtain ⟨C,hs,ht,hlin,hquad,htwo,hsep⟩ := hN b hn A ha hu B hhi
  refine ⟨hqtr,⟨C,hs,hs.groupOrder q,hout A ha hu B C hs ht,charged_le_total C,ht,
    hlin,hquad,htwo,?_⟩,hK b hk A ha hu hmin B hlo⟩
  intro F X h hf hh
  obtain ⟨hok,hτ⟩ := hqtr F.card h hf hh
  have hse := hsep F X h hf hok
  exact ⟨hse,hM b hm B C F X h _ (by positivity) (hτ.trans (min_le_right _ _)) hse⟩

/-- **Power-law corollary.** At threshold `a ≥ M^r`, `1/2 < r < 1`, the
matching bounds are constant multiples of `M log b`, not merely `M J`. -/
theorem theorem12SharpPower (lam Δ P0 C₀ r : ℝ) (hl : 0 < lam) (hd : 0 < Δ)
    (hP : lam/2 < P0) (hC₀ : 0 < C₀) (hr : 1/2 < r) (hr' : r < 1) :
    ∃ c > (0 : ℝ), ∃ Cw > (0 : ℝ), ∀ η c₀ : ℝ, 0 < η → η < 1 → 0 < c₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ cw > (0 : ℝ), ∀ α δ ε : ℝ, 0 < α → 0 < δ → δ ≤ 1/2 → 0 < ε →
    ∀ᶠ b : ℕ in atTop, ∀ B : ℕ, c₀ * 2^b / b ≤ B → (B : ℝ) ≤ C₀ * 2^b / b →
      SharpPrice lam Δ P0 η α δ ε c (((2 : ℝ)^b)^r)
        (cw * 2^b * log b) (Cw * 2^b * log b) q b B := by
  obtain ⟨k,hk,K,hK,N,hN⟩ := power_range lam Δ r hl hr hr'
  obtain ⟨c,hc,Cw,hw,hsharp⟩ := theorem12Sharp lam Δ P0 C₀ hl hd hP hC₀
  refine ⟨c,hc,Cw*K,by positivity,?_⟩
  intro η c₀ hη hη' hc₀ q hq
  obtain ⟨cw,hw',hprice⟩ := hsharp η c₀ hη hη' hc₀ q hq
  refine ⟨cw*k,by positivity,?_⟩
  intro α δ ε hα hδ hδ' he
  filter_upwards [eventually_ge_atTop N,hprice α δ ε hα hδ hδ' he] with b hb hp
  intro B hlo hhi
  obtain ⟨A,ha,hu,heq,hmin,hloJ,hhiJ⟩ := hN b hb
  rw [← heq]
  refine (hp A ha hu hmin B hlo hhi).mono ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_left hloJ (by positivity : 0 ≤ cw * 2^b)]
  · linarith only [mul_le_mul_of_nonneg_left hhiJ (by positivity : 0 ≤ Cw * 2^b)]

#print axioms Thm12.SharpPrice.necessary
#print axioms theorem12Sharp
#print axioms theorem12SharpPower
end
end SelectiveLookup
