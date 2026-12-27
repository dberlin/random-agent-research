module

public import Thm12_Bands
public import Thm12_Exact

/-! # Theorem 12: the sharp wire price

This uses `Circuit.wires`, not the larger total-wire count. The list is shared
by **all** tables and realizes exact prediction (advantage `1/2`). -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup
open Finset Real Thm12 Filter
open scoped Classical
noncomputable section

/-- Converse to Theorem 12. Uniformly in the allowed scale range, if the charged
wire budget is at most `c M J`, there is an eligible restriction for which
`⌊m/4⌋` probes and at most `2^((1-η/2)M)` descriptions suffice for every table.
The constant `4(√2+Δ)` ensures that even the pin/probe pair is admissible.
Only the lower address-balance bound is needed. -/
def Thm12.WirePrice (select : ∀ {b B : ℕ}, Circuit b B 5 → Finset (Fin B × Fin b) →
    Addr b B → ℕ → Finset (Finset (Addr b B) × (Addr b B → Bool)) → ℝ → (Word b → Bool) → Prop) :
    Prop :=
  ∀ lam Δ η c₀ : ℝ, 0 < lam → 0 < Δ → 0 < η → η < 1 → 0 < c₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ A : ℝ, lam ≤ A → A ≤ b / (2 * logb 2 b) →
      4 * (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ (2 : ℝ)^b / (b : ℝ)^A →
      ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B → ∀ C : Circuit b B 5, C.WF → C.GroupOrderLe q →
      C.outputCost ≤ (1-η) * 2^b * log 2 → (C.wires : ℝ) ≤ c * 2^b * numScales lam A →
      ∃ (F : Finset (Fin B × Fin b)) (X : Addr b B)
        (P : Finset (Finset (Addr b B) × (Addr b B → Bool))),
        (2 : ℝ)^b / (b : ℝ)^A ≤ F.card ∧ ProbeOK lam Δ b F.card (mOf lam b F.card / 4) ∧
        (P.card : ℝ) ≤ (2 : ℝ)^((1-η/2) * 2^b) ∧
        ∀ Y, select C F X (mOf lam b F.card / 4) P (1/2) Y

def Theorem12Converse : Prop := WirePrice @Selects
def Theorem12ConverseUpper : Prop := WirePrice @UpperSelects

namespace Thm12

lemma band_admissible {b i : ℕ} {lam A Δ : ℝ} (hl : 0 < lam) (ha : lam ≤ A) (hd : 0 < Δ)
    (hb : 1 ≤ (b : ℝ)) (hi : i < numScales lam A) (hbig : 2 ≤ (b : ℝ)^(lam/40))
    (hmin : 4 * (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ (2 : ℝ)^b / (b : ℝ)^A) :
    let a := TS (2^b) (Lsc lam b i)
    (2 : ℝ)^b / (b : ℝ)^A ≤ a ∧ (a : ℝ) ≤ 2 * ((2 : ℝ)^b / Lsc lam b i) ∧
    (2 : ℝ)^b / Lsc lam b i ≤ 2 * mOf lam b a ∧ ProbeOK lam Δ b a (mOf lam b a / 4) := by
  intro a
  have hb0 : 0 < (b : ℝ) := by linarith
  have hL : 0 < Lsc lam b i := by unfold Lsc; positivity
  have hs := (sig_mono hl (show i ≤ numScales lam A - 1 by omega)).trans (scale_index hl ha).1
  have hlower := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2^b) hL
    (Real.rpow_le_rpow_of_exponent_le hb hs)
  have hupper := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2^b)
    (by positivity : 0 < (b : ℝ)^lam) (Real.rpow_le_rpow_of_exponent_le hb (sig_ge hl i))
  have hac : (2 : ℝ)^b / Lsc lam b i ≤ a := TS_ge _ _
  have hm : (2 : ℝ)^b / Lsc lam b i - 1 ≤ mOf lam b a := by
    rw [mOf,Nat.cast_min]
    refine le_min (by linarith) ?_
    unfold capH Lsc
    linarith [Nat.lt_floor_add_one ((2 : ℝ)^b / (b : ℝ)^lam)]
  have hr : 1 ≤ sqrt ((2 : ℝ)^b) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_pow₀ one_le_two)
  have h4 : 4 ≤ (2 : ℝ)^b / Lsc lam b i := by nlinarith [sqrt2_pos]
  have hm2 : (2 : ℝ)^b / Lsc lam b i ≤ 2 * mOf lam b a := by linarith
  refine ⟨hlower.trans hac,by linarith [TS_lt (2^b) (Lsc lam b i) (by positivity)],hm2,?_⟩
  have hq : 4 * ((↑(mOf lam b a / 4) : ℝ)) ≤ mOf lam b a := by
    exact_mod_cast (show 4 * (mOf lam b a / 4) ≤ mOf lam b a by omega)
  unfold ProbeOK pStar
  refine max_le ?_ (by linarith)
  rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by positivity) two_pos hbig).trans (by linarith)

lemma propagation_allows_free {a b B J : ℕ} {c₀ ν D : ℝ} (C : Circuit b B 5) (lo hi : ℕ)
    (hb : 1 ≤ (b : ℝ)) (hν : 0 < ν) (hc : 10 * ν ≤ c₀) (hD : 1 ≤ D) (hd : D ≤ b)
    (hJ : (J : ℝ) ≤ D) (hB : c₀ * 2^b / b ≤ B)
    (hmed : (medWires C lo hi : ℝ) ≤ ν * 2^b) (ha : (a : ℝ) * D * (1 + lo)^2 ≤ ν * (2 : ℝ)^b)
    (hw : (C.wires : ℝ) ≤ ν / 7 * 2^b * J) :
    (a : ℝ) + 3 * (medWires C lo hi + (C.outWires 0 : ℝ) / (b : ℝ)^2 +
      (C.outWires 0 : ℝ) / D) ≤ B * (b : ℝ) := by
  have hb0 : 0 < (b : ℝ) := by linarith
  have h0 : (C.outWires 0 : ℝ) ≤ C.wires := Nat.cast_le.mpr (by rw [← Wires5.outWires_add]; omega)
  have h1 := h0.trans (hw.trans (mul_le_mul_of_nonneg_left hJ (by positivity)))
  have h2 : (C.outWires 0 : ℝ) / D ≤ ν * 2^b := by
    rw [div_le_iff₀ (by linarith)]
    linarith [show (0 : ℝ) ≤ ν * 2^b * D by positivity]
  have h3 := (div_le_div_of_nonneg_left (Nat.cast_nonneg (C.outWires 0)) (by linarith : 0 < D)
    (by nlinarith : D ≤ (b : ℝ)^2)).trans h2
  have h4 : (a : ℝ) ≤ ν * 2^b := (le_mul_of_one_le_right (by positivity) hD).trans
    ((le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp : (1 : ℝ) ≤ 1 + lo))).trans ha)
  linarith only [h4,hmed,h2,h3,(div_le_iff₀ hb0).mp hB,mul_le_mul_of_nonneg_right hc
    (by positivity : (0 : ℝ) ≤ 2^b)]

end Thm12

set_option maxHeartbeats 1600000 in
theorem Thm12.price_reserve :
  ∀ lam Δ η c₀ : ℝ, 0 < lam → 0 < Δ → 0 < η → η < 1 → 0 < c₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ A : ℝ, lam ≤ A → A ≤ b / (2 * logb 2 b) →
      4 * (sqrt 2 + Δ) * sqrt (2 ^ b) ≤ (2 : ℝ)^b / (b : ℝ)^A →
      ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B → ∀ C : Circuit b B 5, C.WF → C.GroupOrderLe q →
      C.outputCost ≤ (1-3*η/4) * 2^b * log 2 → (C.wires : ℝ) ≤ c * 2^b * numScales lam A →
      ∃ (F : Finset (Fin B × Fin b)) (X : Addr b B)
        (P : Finset (Finset (Addr b B) × (Addr b B → Bool))),
        (2 : ℝ)^b / (b : ℝ)^A ≤ F.card ∧ ProbeOK lam Δ b F.card (mOf lam b F.card / 4) ∧
        (P.card : ℝ) ≤ (2 : ℝ)^((1-η/2) * 2^b) ∧
        ∀ Y, UpperSelects C F X (mOf lam b F.card / 4) P (1/2) Y := by
  intro lam Δ η c₀ hl hd hη _ hc q _
  let K := 4 + 2 * log ((max 4 q : ℕ) : ℝ)
  have hk : 0 < K := by
    have h := log_nonneg (show (1 : ℝ) ≤ (max 4 q : ℕ) by exact_mod_cast (show 1 ≤ max 4 q by omega))
    unfold K; linarith
  let ν := min (c₀/10) (min (1/2) (η * log 2 / (4*K)))
  have h2 := log_pos one_lt_two
  have hν : 0 < ν := by unfold ν; positivity
  have hν1 : ν ≤ c₀/10 := min_le_left _ _
  have hν2 : ν ≤ 1/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hνK : ν ≤ η * log 2 / (4*K) := (min_le_right _ _).trans (min_le_right _ _)
  let r := min (lam/6) 1
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := min_le_right _ _
  have hr2 : r ≤ lam/6 := min_le_left _ _
  have e1 := eventually_atTop.mpr (ev_log_le_rpow r (1 + (1 + |log lam|) / log (5/4)) hr)
  have e2 := eventually_atTop.mpr (ev_const_le_rpow r (18/ν) hr)
  have e3 := eventually_atTop.mpr (ev_const_le_rpow (lam/40) 2 (by positivity))
  have e4 := eventually_atTop.mpr (ev_rpow_le_two_pow 0 (log (q+2)/ν) 1 one_pos)
  refine ⟨ν / 7, by positivity, eventually_atTop.mp ?_⟩
  filter_upwards [e1,e2,e3,e4,eventually_ge_atTop 2] with b hlog hlarge hbig hconst hb
  intro A ha hu hmin B hB C hC hq hL hw
  have hb2 : 2 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb1 : 1 ≤ (b : ℝ) := by linarith
  have hb0 : 0 < (b : ℝ) := by linarith
  let D := (b : ℝ)^r
  have hD : 1 ≤ D := Real.one_le_rpow hb1 hr.le
  have hd' : D ≤ b := by simpa using Real.rpow_le_rpow_of_exponent_le hb1 hr1
  have hJ : (numScales lam A : ℝ) ≤ D := (log_scale_count hl ha hb2 hu).trans hlog
  obtain ⟨i,hi,hm,ho⟩ := cheap_band C hl hb1 (by unfold numScales; omega) hν hw
  let L := Lsc lam b i
  let a := TS (2^b) L
  have h1 : 1 ≤ L := Real.one_le_rpow hb1 (hl.le.trans (sig_ge hl i))
  have hD' : D^2 ≤ L ^ (1/3 : ℝ) := by
    unfold D L Lsc
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb0.le, ← Real.rpow_mul hb0.le]
    exact Real.rpow_le_rpow_of_exponent_le hb1 (by push_cast; linarith [sig_ge hl i])
  obtain ⟨hfree,hac,hma,hok⟩ := band_admissible hl ha hd hb1 hi hbig hmin
  have hcost := band_cost hν h1 hD hD' hlarge hac
  have hpa := propagation_allows_free C _ _ hb1 hν (by linarith) hD hd' hJ hB hm hcost hw
  have hw' : (C.wires : ℝ) ≤ 2^b * D / 8 := by
    refine (hw.trans (mul_le_mul_of_nonneg_left hJ (by positivity))).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right (by linarith : ν / 7 ≤ 1/8)
      (by positivity : (0 : ℝ) ≤ 2^b * D)]
  have hh := band_hubs C h1 hD hD' hma hw'
  have hcon : log (q+2) ≤ ν * 2^b := by
    rw [Real.rpow_zero,mul_one,one_mul,Real.rpow_natCast,div_le_iff₀ hν] at hconst
    linarith
  obtain ⟨F,X,P,hf,hp,hsel⟩ := exact_list C hC q hq _ _ a (mOf lam b a) D ν
    (by positivity) hpa hcost ho hh (min_le_left _ _) hD hcon
  refine ⟨F,X,P,by rw [hf]; exact hfree,by rw [hf]; exact hok,?_,by rw [hf]; exact hsel⟩
  rw [Real.rpow_def_of_pos two_pos]
  refine hp.trans (exp_le_exp.mpr ?_)
  change C.outputCost + ν * 2^b * K ≤ _
  linarith only [hL,mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hνK)
    (by positivity : (0 : ℝ) ≤ 2^b)]

theorem theorem12ConverseUpper : Theorem12ConverseUpper := by
  intro lam Δ η c₀ hl hd hη hη' hc q hq
  obtain ⟨c,hc',N,hN⟩ := price_reserve lam Δ η c₀ hl hd hη hη' hc q hq
  refine ⟨c,hc',N,fun b hb A ha hu hmin B hB C hC hg hL hw => ?_⟩
  refine hN b hb A ha hu hmin B hB C hC hg (hL.trans ?_) hw
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (log_pos one_lt_two).le

theorem theorem12Converse : Theorem12Converse := by
  intro lam Δ η c₀ hl hd hη hη' hc q hq
  obtain ⟨c,hc',N,hN⟩ := theorem12ConverseUpper lam Δ η c₀ hl hd hη hη' hc q hq
  refine ⟨c,hc',N,fun b hb A ha hu hmin B hB C hC hg hL hw => ?_⟩
  obtain ⟨F,X,P,hf,hp,hs,ht⟩ := hN b hb A ha hu hmin B hB C hC hg hL hw
  exact ⟨F,X,P,hf,hp,hs,fun Y => (ht Y).selects⟩

#print axioms theorem12ConverseUpper
#print axioms theorem12Converse
end
end SelectiveLookup
