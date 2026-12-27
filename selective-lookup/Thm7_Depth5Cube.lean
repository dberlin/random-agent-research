module

public import Thm7_Sketch
public import Depth5Core

/-!
# Depth five: fiber version of the full-row restriction

At a fixed number of polynomially separated scales we can afford to leave
all eligible bits free. In particular there is no additional thinning step.
The wire accounting is that of Theorem 1, with a single moment for all labels.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical BigOperators

noncomputable section

namespace Thm7

variable {b B : ℕ}

theorem cube_sketch {G : Type*} [AddCommGroup G] (u' : Addr b B → G)
    (v' : (Word b → Bool) → G) (w : G) (C : Circuit b B 5) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (hb : 1 ≤ b) (lo hi : ℕ) (hhi : 0 < hi) (π : PA b B) (X : Addr b B) (hX : π.Agrees X)
    (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1)
    {β Γ lam m D Lmax μ : ℝ} (hμ : 0 < μ) (hβ : 0 < β) (_hβ1 : β < 1) (hlam : 0 < lam)
    (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hk1 : μ / 4 ≤ ((freeRows (freeBits π R)).card : ℝ))
    (hk2 : ((freeRows (freeBits π R)).card : ℝ) ≤ 3 * μ)
    (hL1 : ∑ a : Word b, |∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a
        - ((freeRows (freeBits π R)).card : ℝ) / 2 ^ b| ≤ Γ * (freeRows (freeBits π R)).card)
    (hD : D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * μ))
    (hL : C.outputCost ≤ Lmax)
    (hbud : 3 * μ * b ^ 3 * Real.log 2
        + ((1 + (lo : ℝ)) ^ 2 * (3 * μ * b ^ 3) + (medOut C lo hi : ℝ))
            * Real.log ((max 4 q : ℕ) : ℝ)
        + (C.wires : ℝ) / hi * Real.log 2 + Lmax + Real.log (q + 2)
        + 3 * μ * b * Real.log 2 ≤ D) :
    sketchCubeCorr u' v' w C (freeBits π R) X ≤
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
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hhiR : (0 : ℝ) < hi := by exact_mod_cast hhi
  have hθ' : 4 ≤ lam * m * 2 ^ b / ((freeRows (freeBits π R)).card : ℝ) := by
    refine hθ.trans ?_
    gcongr
  -- the free bits
  have hF : ((freeBits π R).card : ℝ) ≤ 3 * μ * b := by
    have h1 : ((freeBits π R).card : ℝ) ≤ ((freeRows (freeBits π R)).card : ℝ) * b := by
      exact_mod_cast Depth4.card_free_le (freeBits π R)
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
  have hKn : (knownTotal C (liveGates C π R) (Hub5 C hi) : ℝ) ≤
      (1 + (lo : ℝ)) ^ 2 * (3 * μ * b ^ 3) + (medOut C lo hi : ℝ) := by
    have h1 := Wires5.knownTotal_le C hC lo hi π R hb hload
    have h2 := mul_le_mul_of_nonneg_left hbF (by positivity : (0 : ℝ) ≤ (1 + (lo : ℝ)) ^ 2)
    linarith
  -- hubs
  have hHub : (hubTotal C (Hub5 C hi) : ℝ) ≤ (C.wires : ℝ) / hi := by
    rw [le_div_iff₀ hhiR]
    have h1 := Wires5.hubTotal_mul_le C hi
    have h2 := Wires5.outWires_add C
    have h3 : hubTotal C (Hub5 C hi) * hi ≤ C.wires := by omega
    exact_mod_cast h3
  have e1 : (2 : ℝ) ^ (liveGates C π R).card ≤ Real.exp (3 * μ * b ^ 3 * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hLive hlog2)
  have e2 : (((max 4 q : ℕ) : ℝ)) ^ knownTotal C (liveGates C π R) (Hub5 C hi) ≤
      Real.exp (((1 + (lo : ℝ)) ^ 2 * (3 * μ * b ^ 3) + (medOut C lo hi : ℝ)) *
        Real.log ((max 4 q : ℕ) : ℝ)) := by
    rw [Depth4.pow_eq_exp hQ0]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hKn hlogQ)
  have e3 : (2 : ℝ) ^ hubTotal C (Hub5 C hi) ≤ Real.exp ((C.wires : ℝ) / hi * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hHub hlog2)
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
      (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (Hub5 C hi) *
        2 ^ hubTotal C (Hub5 C hi) *
          (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1)) ≤ Real.exp D := by
    calc (2 : ℝ) ^ (liveGates C π R).card *
          (max 4 q : ℕ) ^ knownTotal C (liveGates C π R) (Hub5 C hi) *
            2 ^ hubTotal C (Hub5 C hi) *
              (Real.exp C.outputCost * (q + 2 ^ (freeBits π R).card + 1))
        ≤ Real.exp (3 * μ * b ^ 3 * Real.log 2) *
            Real.exp (((1 + (lo : ℝ)) ^ 2 * (3 * μ * b ^ 3) + (medOut C lo hi : ℝ)) *
              Real.log ((max 4 q : ℕ) : ℝ)) *
            Real.exp ((C.wires : ℝ) / hi * Real.log 2) *
            (Real.exp Lmax * Real.exp (Real.log (q + 2) + 3 * μ * b * Real.log 2)) := by
          gcongr
      _ = Real.exp (3 * μ * b ^ 3 * Real.log 2
            + ((1 + (lo : ℝ)) ^ 2 * (3 * μ * b ^ 3) + (medOut C lo hi : ℝ)) *
              Real.log ((max 4 q : ℕ) : ℝ)
            + (C.wires : ℝ) / hi * Real.log 2
            + (Lmax + (Real.log (q + 2) + 3 * μ * b * Real.log 2))) := by
          simp only [Real.exp_add]
      _ ≤ Real.exp D := Real.exp_le_exp.2 (by linarith)
  have h := sketch_cube_le_l1 u' v' w C hC q hq π X hX R (Hub5 C hi) hne hlam hm0 hm1 hD0 hβ
    hL1 hD hθ' hP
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
  rw [Real.exp_add, Real.exp_add, mul_assoc (Real.exp _) (Real.exp _) (Real.exp _)]
  exact mul_le_mul e3 (mul_le_mul e6 e7 (by positivity) (by positivity))
    (by positivity) (by positivity)

theorem core5F {b B : ℕ} {G : Type*} [AddCommGroup G] (u' : Addr b B → G)
    (v' : (Word b → Bool) → G) (w : G) (C : Circuit b B 5) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (hb : 1 ≤ b) (hB : 0 < B) (r u v lo hi t nd : ℕ) (hu : 1 ≤ u) (huv : u ≤ v) (hhi : 0 < hi)
    {δ γ β Γ lam m D Lmax : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hγ : 0 ≤ γ) (hβ : 0 < β) (hβ1 : β < 1)
    (hlam : 0 < lam) (hm0 : 0 < m) (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hdef : (nd : ℝ) + (t : ℝ) / ((v + 1 - u : ℕ) : ℝ) ≤ δ * B / 32)
    (hΓ : 13 * γ + δ + 5 * Real.sqrt (2 ^ b / ((B : ℝ) / 2 ^ r / 4 * 2 ^ u)) ≤ Γ)
    (hD : D ≤ 2 ^ b * (Real.log 2 - (Real.exp (-2 * lam * (1 - β)) + Γ / β) - lam * (1 - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)))
    (hL : C.outputCost ≤ Lmax)
    (hbud : 3 * ((B : ℝ) / 2 ^ r) * b ^ 3 * Real.log 2
        + ((1 + (lo : ℝ)) ^ 2 * (3 * ((B : ℝ) / 2 ^ r) * b ^ 3) + (medOut C lo hi : ℝ))
            * Real.log ((max 4 q : ℕ) : ℝ)
        + (C.wires : ℝ) / hi * Real.log 2 + Lmax + Real.log (q + 2)
        + 3 * ((B : ℝ) / 2 ^ r) * b * Real.log 2 ≤ D) :
    term u' v' C w ≤
      Real.exp ((medWires C lo hi : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2) *
          ((3 + Real.exp (-1)) / 4) ^ t
        + 2 ^ B * (Real.exp v * ((1 + Real.exp (-1)) / 2) ^ b) ^ nd
        + Real.exp (-((B : ℝ) / 2 ^ r) / 8) + Real.exp (-((B : ℝ) / 2 ^ r))
        + Real.exp (-(δ * ((B : ℝ) / 2 ^ r)) / 16)
        + 2 * Real.exp (-(γ ^ 2 * ((B : ℝ) / 2 ^ r)) / 32)
        + Real.exp ((C.wires : ℝ) / hi * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  have hB' : (0 : ℝ) < B := by exact_mod_cast hB
  have hμ : 0 < (B : ℝ) / 2 ^ r := by positivity
  obtain ⟨Bad, hBad, hgood⟩ :=
    exists_bad5 (wireKills C) (price4 C lo hi) (Wires4.price4_nonneg C lo hi) r hu huv
      hδ hδ1 hγ t nd hdef
  have hstep : Real.exp (∑ e, price4 C lo hi e) * ((3 + Real.exp (-1)) / 4) ^ t ≤
      Real.exp ((medWires C lo hi : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2) *
        ((3 + Real.exp (-1)) / 4) ^ t :=
    mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.2 (Wires4.sum_price4_le C lo hi))
      (by positivity : (0 : ℝ) ≤ ((3 + Real.exp (-1)) / 4) ^ t)
  have hcorr := term_le_bad_add u' v' w C
    (fun (ωφ : Sel r B × Addr b B) X =>
      freeOf5 (wireKills C) (price4 C lo hi) u v ωφ.1 ωφ.2 X)
    (fun ωφ => freeConsistent_freeOf5 (wireKills C) (price4 C lo hi) u v ωφ.1 ωφ.2) Bad
    (τ := Real.exp ((C.wires : ℝ) / hi * Real.log 2 + (B : ℝ) / 2 ^ r / 4 * Real.log m
            + 18 * ((B : ℝ) / 2 ^ r) ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))))
    (Real.exp_pos _).le
    (fun ωφ X hnb => by
      obtain ⟨hk1, hk2, hl1⟩ := hgood ωφ.1 ωφ.2 X hnb
      exact cube_sketch u' v' w C hC q hq hb lo hi hhi
        (markPA (wireKills C) (price4 C lo hi) ωφ.2 X) X
        (markPA_agrees (wireKills C) (price4 C lo hi) ωφ.2 X)
        (keptRows (wireKills C) (price4 C lo hi) u v ωφ.1 ωφ.2 X)
        (fun i j h => load_markPA_lt (wireKills C) (price4 C lo hi)
          (Wires4.price4_nonneg C lo hi) ωφ.2 X i j h)
        hμ hβ hβ1 hlam hm0 hm1 hD0 hk1 hk2
        (hl1.trans (Depth5.l1_good hμ hk1 hΓ)) hD hθ hL hbud)
  linarith

end Thm7

end

end SelectiveLookup
