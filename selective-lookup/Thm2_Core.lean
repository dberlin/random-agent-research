module

public import Wires4
public import CubeBound
public import ExposureGood
public import Depth4Core

/-!
# Theorem 2: the correlation bound for arbitrary prices and hubs

`thm2_core` is the analogue of `depth4_core` for any depth, any nonnegative
prices on the pin positions and any family of hubs. The bookkeeping of the
circuit enters through one hypothesis: at every restriction at which each
unexposed bit has load less than one, the numbers of live gates and of known
pins are bounded.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Thm2

variable {b B d : ℕ}

/-- The bound on one cube of the restriction. -/
theorem cube_good (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (Hub : ℕ → Finset ℕ) (π : PA b B) (X : Addr b B) (hX : π.Agrees X)
    (R : Finset (Fin B))
    {δ lam m D Lmax μ NL NK H : ℝ} (hμ : 0 < μ) (hδ : 0 ≤ δ) (hlam : 0 < lam) (hm0 : 0 < m)
    (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hk1 : μ / 4 ≤ ((freeRows (freeBits π R)).card : ℝ))
    (hk2 : ((freeRows (freeBits π R)).card : ℝ) ≤ 3 * μ)
    (hpool : ∀ a : Word b, ∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a ≤
      (1 + δ) * (freeRows (freeBits π R)).card / 2 ^ b)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * μ))
    (hL : C.outputCost ≤ Lmax)
    (hNL : ((liveGates C π R).card : ℝ) ≤ NL)
    (hNK : (knownTotal C (liveGates C π R) Hub : ℝ) ≤ NK)
    (hH : (hubTotal C Hub : ℝ) ≤ H)
    (hbud : NL * Real.log 2 + NK * Real.log ((max 4 q : ℕ) : ℝ)
        + H * Real.log 2 + Lmax + Real.log (q + 2)
        + 3 * μ * b * Real.log 2 ≤ D) :
    cubeCorr C (freeBits π R) X ≤
      Real.exp (H * Real.log 2 + μ / 4 * Real.log m
        + 18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  have hk0 : (0 : ℝ) < ((freeRows (freeBits π R)).card : ℝ) := by linarith
  have hne : (freeRows (freeBits π R)).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast hk0)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hQ4 : (4 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast le_max_left 4 q
  have hQ0 : (0 : ℝ) < ((max 4 q : ℕ) : ℝ) := by linarith
  have hlogQ : 0 ≤ Real.log ((max 4 q : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hθ' : 4 ≤ lam * m * 2 ^ b / ((freeRows (freeBits π R)).card : ℝ) := by
    refine hθ.trans ?_
    gcongr
  have hF : ((freeBits π R).card : ℝ) ≤ 3 * μ * b := by
    have h1 : ((freeBits π R).card : ℝ) ≤ ((freeRows (freeBits π R)).card : ℝ) * b := by
      exact_mod_cast Depth4.card_free_le (freeBits π R)
    exact h1.trans (mul_le_mul_of_nonneg_right hk2 hb0)
  have e1 : (2 : ℝ) ^ (liveGates C π R).card ≤ Real.exp (NL * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hNL hlog2)
  have e2 : (((max 4 q : ℕ) : ℝ)) ^ knownTotal C (liveGates C π R) Hub ≤
      Real.exp (NK * Real.log ((max 4 q : ℕ) : ℝ)) := by
    rw [Depth4.pow_eq_exp hQ0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hNK hlogQ)
  have e3 : (2 : ℝ) ^ hubTotal C Hub ≤ Real.exp (H * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hH hlog2)
  have e4 : Real.exp C.outputCost ≤ Real.exp Lmax := Real.exp_le_exp.2 hL
  have e5 : (q : ℝ) + 2 ^ (freeBits π R).card + 1 ≤
      Real.exp (Real.log (q + 2) + 3 * μ * b * Real.log 2) := by
    have h1 : (1 : ℝ) ≤ 2 ^ (freeBits π R).card := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (freeBits π R).card ≤ Real.exp (3 * μ * b * Real.log 2) := by
      rw [Depth4.pow_eq_exp (by norm_num)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hF hlog2)
    rw [Real.exp_add, Real.exp_log (by linarith)]
    calc (q : ℝ) + 2 ^ (freeBits π R).card + 1 ≤ (q + 2) * 2 ^ (freeBits π R).card := by
          nlinarith [mul_nonneg hq0 (sub_nonneg.2 h1)]
      _ ≤ (q + 2) * Real.exp (3 * μ * b * Real.log 2) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
  have hP : (2 : ℝ) ^ (liveGates C π R).card *
      (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) Hub *
        2 ^ hubTotal C Hub *
          (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤ Real.exp D := by
    calc (2 : ℝ) ^ (liveGates C π R).card *
          (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) Hub *
            2 ^ hubTotal C Hub *
              (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1))
        ≤ Real.exp (NL * Real.log 2) *
            Real.exp (NK * Real.log ((max 4 q : ℕ) : ℝ)) *
            Real.exp (H * Real.log 2) *
            (Real.exp Lmax * Real.exp (Real.log (q + 2) + 3 * μ * b * Real.log 2)) := by
          gcongr
      _ = Real.exp (NL * Real.log 2
            + NK * Real.log ((max 4 q : ℕ) : ℝ)
            + H * Real.log 2
            + (Lmax + (Real.log (q + 2) + 3 * μ * b * Real.log 2))) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp D := Real.exp_le_exp.2 (by linarith)
  have h := cube_corr_le C hC q hq π X hX R Hub hne hlam hm0 hm1 hδ hD0 hpool hD hθ' hP
  refine h.trans ?_
  have hlogm : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  have e6 : m ^ (freeRows (freeBits π R)).card ≤ Real.exp (μ / 4 * Real.log m) := by
    rw [Depth4.pow_eq_exp hm0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonpos_right hk1 hlogm)
  have hsq : 2 * ((freeRows (freeBits π R)).card : ℝ) ^ 2 ≤ 18 * μ ^ 2 := by
    have h9 : ((freeRows (freeBits π R)).card : ℝ) ^ 2 ≤ (3 * μ) ^ 2 :=
      pow_le_pow_left₀ hk0.le hk2 2
    have h9' : (3 * μ) ^ 2 = 9 * μ ^ 2 := by ring
    linarith
  have hc : 0 < lam * m * 2 ^ b := by positivity
  have hd : 0 ≤ 1 + 2 / (lam * m) := by positivity
  have e7 : Real.exp (2 * ((freeRows (freeBits π R)).card : ℝ) ^ 2 * Real.log 2 /
        (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) ≤
      Real.exp (18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
    refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ hd)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hlog2) hc.le
  rw [Real.exp_add, Real.exp_add]
  gcongr

end Thm2

/-- **Theorem 2, before the choice of prices and parameters.** For nonnegative
prices of total at most `P` and hubs numbering at most `H`, if at every
restriction with all unexposed loads below one and at most `3 μ b` free bits the
live gates number at most `NL` and the known pins at most `NK`, the correlation
is at most the step tail of the greedy exposure, plus the four tails of the good
event, plus the bound on a good cube. Here `μ = B / 2 ^ r`. -/
theorem thm2_core {b B d : ℕ} (C : Circuit b B d) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (hB : 0 < B) (price : PinIx C → ℝ) (hprice : ∀ e, 0 ≤ price e) (Hub : ℕ → Finset ℕ)
    (r r₀ t : ℕ) (hr₀ : r₀ < b)
    {δ lam m D Lmax P NL NK H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 < lam) (hm0 : 0 < m)
    (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (ht : (t : ℝ) ≤ δ * (r₀ + 1) * B / 32)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)))
    (hL : C.outputCost ≤ Lmax)
    (hP : ∑ e, price e ≤ P)
    (hH : (hubTotal C Hub : ℝ) ≤ H)
    (hbook : ∀ (π : PA b B) (R : Finset (Fin B)),
      (∀ i j, π i j = none → load (wireKills C) price π i j < 1) →
      ((freeBits π R).card : ℝ) ≤ 3 * ((B : ℝ) / 2 ^ r) * b →
      ((liveGates C π R).card : ℝ) ≤ NL ∧ (knownTotal C (liveGates C π R) Hub : ℝ) ≤ NK)
    (hbud : NL * Real.log 2 + NK * Real.log ((max 4 q : ℕ) : ℝ)
        + H * Real.log 2 + Lmax + Real.log (q + 2)
        + 3 * ((B : ℝ) / 2 ^ r) * b * Real.log 2 ≤ D) :
    C.corr ≤
      Real.exp P * ((1 + Real.exp (-1)) / 2) ^ t
        + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
        + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
        + 2 ^ b * Real.exp (-(δ ^ 2 * ((B : ℝ) / 2 ^ r)) / (128 * 2 ^ r₀))
        + Real.exp (H * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hμ : 0 < (B : ℝ) / 2 ^ r := by positivity
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  obtain ⟨Bad, hBad, hgood⟩ :=
    exists_bad (priceStrategy (wireKills C) price) r hr₀ hδ hδ1 t ht
  have hstep := steps_tail (b := b) (B := B) (wireKills C) price hprice t
  have hstep' := hstep.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 hP)
    (by positivity : (0 : ℝ) ≤ ((1 + Real.exp (-1)) / 2) ^ t))
  have hcorr := corr_le_bad_add C
    (fun ω X => freeOf (priceStrategy (wireKills C) price) r₀ ω X)
    (fun ω => freeConsistent_freeOf (priceStrategy (wireKills C) price) r₀ ω) Bad
    (τ := Real.exp (H * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))))
    (Real.exp_pos _).le
    (fun ω X hnb => by
      obtain ⟨-, hk1, hk2, hpool⟩ := hgood ω X hnb
      have hload : ∀ i j, (priceStrategy (wireKills C) price).leaf X i j = none →
          load (wireKills C) price ((priceStrategy (wireKills C) price).leaf X) i j < 1 :=
        fun i j h => load_leaf_lt (wireKills C) price X i j h
      have hF : ((freeBits ((priceStrategy (wireKills C) price).leaf X)
          (goodRows (priceStrategy (wireKills C) price) r₀ ω X)).card : ℝ) ≤
          3 * ((B : ℝ) / 2 ^ r) * b := by
        have h1 : ((freeBits ((priceStrategy (wireKills C) price).leaf X)
            (goodRows (priceStrategy (wireKills C) price) r₀ ω X)).card : ℝ) ≤
            ((freeRows (freeBits ((priceStrategy (wireKills C) price).leaf X)
              (goodRows (priceStrategy (wireKills C) price) r₀ ω X))).card : ℝ) * b := by
          exact_mod_cast Depth4.card_free_le _
        exact h1.trans (mul_le_mul_of_nonneg_right hk2 hb0)
      obtain ⟨hNL, hNK⟩ := hbook _ _ hload hF
      exact Thm2.cube_good C hC q hq Hub
        ((priceStrategy (wireKills C) price).leaf X) X
        (Strategy.agrees_run _ X (B * b))
        (goodRows (priceStrategy (wireKills C) price) r₀ ω X)
        hμ hδ.le hlam hm0 hm1 hD0 hk1 hk2 hpool hD hθ hL hNL hNK hH hbud)
  linarith

end

end SelectiveLookup
