module

public import Wires4
public import CubeBound
public import ExposureGood

/-!
# Depth four: the correlation bound before the choice of parameters

`depth4_core` assembles the greedy exposure by prices (`steps_tail`), the good
event of the restriction (`exists_bad`), the reduction to cubes
(`corr_le_bad_add`), the conditional bound on a cube (`cube_corr_le`) and the
depth-four bookkeeping of `Wires4`.

* `cube_good`: the bound on one cube, with the number of free rows between
  `μ / 4` and `3 μ`.
* `depth4_core`: the bound on the correlation of a depth-four circuit.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Depth4

variable {b B : ℕ}

theorem pow_eq_exp {a : ℝ} (ha : 0 < a) (n : ℕ) : a ^ n = Real.exp (n * Real.log a) := by
  rw [Real.exp_nat_mul, Real.exp_log ha]

/-- Each free bit lies in a row having a free bit, and a row has `b` bits. -/
theorem card_free_le (F : Finset (Fin B × Fin b)) : F.card ≤ (freeRows F).card * b := by
  have h : F ⊆ freeRows F ×ˢ (univ : Finset (Fin b)) := by
    intro ij hij
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨ij, hij, rfl⟩, Finset.mem_univ _⟩
  calc F.card ≤ (freeRows F ×ˢ (univ : Finset (Fin b))).card := Finset.card_le_card h
    _ = (freeRows F).card * b := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]

/-- The bound on one cube of the restriction. -/
theorem cube_good (C : Circuit b B 4) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (hb : 1 ≤ b) (lo hi : ℕ) (hhi : 0 < hi) (π : PA b B) (X : Addr b B) (hX : π.Agrees X)
    (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1)
    {δ lam m D Lmax μ : ℝ} (hμ : 0 < μ) (hδ : 0 ≤ δ) (hlam : 0 < lam) (hm0 : 0 < m)
    (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hk1 : μ / 4 ≤ ((freeRows (freeBits π R)).card : ℝ))
    (hk2 : ((freeRows (freeBits π R)).card : ℝ) ≤ 3 * μ)
    (hpool : ∀ a : Word b, ∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a ≤
      (1 + δ) * (freeRows (freeBits π R)).card / 2 ^ b)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * μ))
    (hL : C.outputCost ≤ Lmax)
    (hbud : 3 * μ * b ^ 3 * Real.log 2
        + (1 + lo) * (3 * μ * b ^ 3) * Real.log ((max 4 q : ℕ) : ℝ)
        + (C.wires : ℝ) / hi * Real.log 2 + Lmax + Real.log (q + 2)
        + 3 * μ * b * Real.log 2 ≤ D) :
    cubeCorr C (freeBits π R) X ≤
      Real.exp ((C.wires : ℝ) / hi * Real.log 2 + μ / 4 * Real.log m
        + 18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  have hk0 : (0 : ℝ) < ((freeRows (freeBits π R)).card : ℝ) := by linarith
  have hne : (freeRows (freeBits π R)).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast hk0)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hQ4 : (4 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast le_max_left 4 q
  have hQ0 : (0 : ℝ) < ((max 4 q : ℕ) : ℝ) := by linarith
  have hlogQ : 0 ≤ Real.log ((max 4 q : ℕ) : ℝ) := Real.log_nonneg (by linarith)
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hlo0 : (0 : ℝ) ≤ lo := Nat.cast_nonneg lo
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hθ' : 4 ≤ lam * m * 2 ^ b / ((freeRows (freeBits π R)).card : ℝ) := by
    refine hθ.trans ?_
    gcongr
  -- the free bits
  have hF : ((freeBits π R).card : ℝ) ≤ 3 * μ * b := by
    have h1 : ((freeBits π R).card : ℝ) ≤ ((freeRows (freeBits π R)).card : ℝ) * b := by
      exact_mod_cast card_free_le (freeBits π R)
    exact h1.trans (mul_le_mul_of_nonneg_right hk2 hb0)
  have hbF : (b : ℝ) ^ 2 * (freeBits π R).card ≤ 3 * μ * b ^ 3 := by
    calc (b : ℝ) ^ 2 * (freeBits π R).card ≤ (b : ℝ) ^ 2 * (3 * μ * b) :=
          mul_le_mul_of_nonneg_left hF (by positivity)
      _ = 3 * μ * b ^ 3 := by ring
  -- live gates
  have hLive : ((liveGates C π R).card : ℝ) ≤ 3 * μ * b ^ 3 := by
    have h1 : ((liveGates C π R).card : ℝ) ≤
        (((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card : ℕ) : ℝ) :=
      Nat.cast_le.2 (Wires4.card_live_le C π R)
    exact h1.trans ((Wires4.live_wires_le C lo hi π R hb hload).trans hbF)
  -- known pins
  have hKn : (knownTotal C (liveGates C π R) (Hub4 C hi) : ℝ) ≤ (1 + lo) * (3 * μ * b ^ 3) :=
    (Wires4.knownTotal_le C hC lo hi π R hb hload).trans
      (mul_le_mul_of_nonneg_left hbF (by positivity))
  -- hubs
  have hHub : (hubTotal C (Hub4 C hi) : ℝ) ≤ (C.wires : ℝ) / hi := by
    rw [le_div_iff₀ hhiR]
    have h1 := Wires4.hubTotal_mul_le C hi
    have h2 := Wires4.outWires_add C
    have h3 : hubTotal C (Hub4 C hi) * hi ≤ C.wires := by omega
    exact_mod_cast h3
  have e1 : (2 : ℝ) ^ (liveGates C π R).card ≤ Real.exp (3 * μ * b ^ 3 * Real.log 2) := by
    rw [pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hLive hlog2)
  have e2 : (((max 4 q : ℕ) : ℝ)) ^ knownTotal C (liveGates C π R) (Hub4 C hi) ≤
      Real.exp ((1 + lo) * (3 * μ * b ^ 3) * Real.log ((max 4 q : ℕ) : ℝ)) := by
    rw [pow_eq_exp hQ0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKn hlogQ)
  have e3 : (2 : ℝ) ^ hubTotal C (Hub4 C hi) ≤ Real.exp ((C.wires : ℝ) / hi * Real.log 2) := by
    rw [pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hHub hlog2)
  have e4 : Real.exp C.outputCost ≤ Real.exp Lmax := Real.exp_le_exp.2 hL
  have e5 : (q : ℝ) + 2 ^ (freeBits π R).card + 1 ≤
      Real.exp (Real.log (q + 2) + 3 * μ * b * Real.log 2) := by
    have h1 : (1 : ℝ) ≤ 2 ^ (freeBits π R).card := one_le_pow₀ (by norm_num)
    have h2 : (2 : ℝ) ^ (freeBits π R).card ≤ Real.exp (3 * μ * b * Real.log 2) := by
      rw [pow_eq_exp (by norm_num)]
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hF hlog2)
    rw [Real.exp_add, Real.exp_log (by linarith)]
    calc (q : ℝ) + 2 ^ (freeBits π R).card + 1 ≤ (q + 2) * 2 ^ (freeBits π R).card := by
          nlinarith [mul_nonneg hq0 (sub_nonneg.2 h1)]
      _ ≤ (q + 2) * Real.exp (3 * μ * b * Real.log 2) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
  have hP : (2 : ℝ) ^ (liveGates C π R).card *
      (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (Hub4 C hi) *
        2 ^ hubTotal C (Hub4 C hi) *
          (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤ Real.exp D := by
    calc (2 : ℝ) ^ (liveGates C π R).card *
          (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (Hub4 C hi) *
            2 ^ hubTotal C (Hub4 C hi) *
              (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1))
        ≤ Real.exp (3 * μ * b ^ 3 * Real.log 2) *
            Real.exp ((1 + lo) * (3 * μ * b ^ 3) * Real.log ((max 4 q : ℕ) : ℝ)) *
            Real.exp ((C.wires : ℝ) / hi * Real.log 2) *
            (Real.exp Lmax * Real.exp (Real.log (q + 2) + 3 * μ * b * Real.log 2)) := by
          gcongr
      _ = Real.exp (3 * μ * b ^ 3 * Real.log 2
            + (1 + lo) * (3 * μ * b ^ 3) * Real.log ((max 4 q : ℕ) : ℝ)
            + (C.wires : ℝ) / hi * Real.log 2
            + (Lmax + (Real.log (q + 2) + 3 * μ * b * Real.log 2))) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp D := Real.exp_le_exp.2 (by linarith)
  have h := cube_corr_le C hC q hq π X hX R (Hub4 C hi) hne hlam hm0 hm1 hδ hD0 hpool hD hθ' hP
  refine h.trans ?_
  have hlogm : Real.log m ≤ 0 := Real.log_nonpos hm0.le hm1
  have e6 : m ^ (freeRows (freeBits π R)).card ≤ Real.exp (μ / 4 * Real.log m) := by
    rw [pow_eq_exp hm0]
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

end Depth4

/-- **Depth four, before the choice of parameters.** The correlation of a
depth-four circuit is at most the step tail of the greedy exposure, plus the
four tails of the good event, plus the bound on a good cube. -/
theorem depth4_core {b B : ℕ} (C : Circuit b B 4) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (hb : 1 ≤ b) (hB : 0 < B) (r r₀ lo hi t : ℕ) (hr₀ : r₀ < b) (hhi : 0 < hi)
    {δ lam m D Lmax : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1)
    (hD0 : 0 ≤ D)
    (ht : (t : ℝ) ≤ δ * (r₀ + 1) * B / 32)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)))
    (hL : C.outputCost ≤ Lmax)
    (hbud : 3 * ((B : ℝ) / 2 ^ r) * b ^ 3 * Real.log 2
        + (1 + lo) * (3 * ((B : ℝ) / 2 ^ r) * b ^ 3) * Real.log ((max 4 q : ℕ) : ℝ)
        + (C.wires : ℝ) / hi * Real.log 2 + Lmax + Real.log (q + 2)
        + 3 * ((B : ℝ) / 2 ^ r) * b * Real.log 2 ≤ D) :
    C.corr ≤
      Real.exp ((medWires C lo hi : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2) *
          ((1 + Real.exp (-1)) / 2) ^ t
        + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
        + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
        + 2 ^ b * Real.exp (-(δ ^ 2 * ((B : ℝ) / 2 ^ r)) / (128 * 2 ^ r₀))
        + Real.exp ((C.wires : ℝ) / hi * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hμ : 0 < (B : ℝ) / 2 ^ r := by positivity
  obtain ⟨Bad, hBad, hgood⟩ :=
    exists_bad (priceStrategy (wireKills C) (price4 C lo hi)) r hr₀ hδ hδ1 t ht
  have hstep := steps_tail (b := b) (B := B) (wireKills C) (price4 C lo hi)
    (Wires4.price4_nonneg C lo hi) t
  have hstep' := hstep.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (Wires4.sum_price4_le C lo hi))
    (by positivity : (0 : ℝ) ≤ ((1 + Real.exp (-1)) / 2) ^ t))
  have hcorr := corr_le_bad_add C
    (fun ω X => freeOf (priceStrategy (wireKills C) (price4 C lo hi)) r₀ ω X)
    (fun ω => freeConsistent_freeOf (priceStrategy (wireKills C) (price4 C lo hi)) r₀ ω) Bad
    (τ := Real.exp ((C.wires : ℝ) / hi * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))))
    (Real.exp_pos _).le
    (fun ω X hnb => by
      obtain ⟨-, hk1, hk2, hpool⟩ := hgood ω X hnb
      exact Depth4.cube_good C hC q hq hb lo hi hhi
        ((priceStrategy (wireKills C) (price4 C lo hi)).leaf X) X
        (Strategy.agrees_run _ X (B * b))
        (goodRows (priceStrategy (wireKills C) (price4 C lo hi)) r₀ ω X)
        (fun i j h => load_leaf_lt (wireKills C) (price4 C lo hi) X i j h)
        hμ hδ.le hlam hm0 hm1 hD0 hk1 hk2 hpool hD hθ hL hbud)
  linarith

end

end SelectiveLookup

#print axioms SelectiveLookup.depth4_core
