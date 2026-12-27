module

public import Thm2_Depth4

@[expose] public section

namespace SelectiveLookup.Thm2.Prices

open Finset Filter
open scoped Classical NNReal

noncomputable section

variable {b B : ℕ} (C : Circuit b B 4)

def dest (e : PinIx C) : Option ℕ :=
  if (e.1 : ℕ) = 1 then some (e.2.1 : ℕ) else none

def extra (d : ℕ → ℝ≥0) (H : Finset ℕ) : Option ℕ → ℝ
  | none => 0
  | some i => if i ∈ H then 0 else d i

variable (a : PinIx C → ℝ≥0) (d : ℕ → ℝ≥0)

def cost (H : Finset ℕ) (e : PinIx C) : ℝ := a e + extra d H (dest C e)

def total : ℝ := ∑ e ∈ univ.filter (fun e : PinIx C => e.src ≠ none), (a e : ℝ)

def upper : ℝ := ((∑ i ∈ range (C.width 1), d i : ℝ≥0) : ℝ)

def clipped (H : Finset ℕ) (t : ℝ) (e : PinIx C) : ℝ :=
  if e.src ≠ none then min 1 (t * cost C a d H e) else 0

theorem clipped_nonneg (H : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) (e : PinIx C) :
    0 ≤ clipped C a d H t e := by
  have he : 0 ≤ extra d H (dest C e) := by
    cases dest C e with
    | none => exact le_rfl
    | some i => simp only [extra]; split <;> positivity
  unfold clipped cost
  split
  · exact le_min zero_le_one (by positivity)
  · exact le_rfl

theorem live_cost (H : Finset ℕ) {t : ℝ} (ht : 0 < t) (π : PA b B) (R : Finset (Fin B))
    (hl : ∀ i j, π i j = none → load (wireKills C) (clipped C a d H t) π i j < 1) :
    ∑ e ∈ liveWires C π R, cost C a d H e ≤ ((freeBits π R).card : ℝ) / t := by
  have hp := clipped_nonneg C a d H ht.le
  have he : ∀ e ∈ liveWires C π R, clipped C a d H t e = t * cost C a d H e := by
    intro e he
    have h := price_lt_one C _ hp π R hl he
    obtain ⟨s, -, hs⟩ := mem_liveWires.1 he
    simp only [clipped, hs, ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte] at h ⊢
    exact min_eq_right (le_of_not_ge fun hge => (lt_irrefl (1 : ℝ)) (by rwa [min_eq_left hge] at h))
  have h := live_sum_le C _ hp π R hl
  rwa [sum_congr rfl he, ← mul_sum, mul_comm, ← le_div_iff₀ ht] at h

/-- A single list covers all table assignments and every realized hub fiber. -/
def Paths (H : Finset ℕ) (π : PA b B) (X : Addr b B) (R : Finset (Fin B)) (D : ℝ) : Prop :=
  ∃ P : Finset (Finset (Addr b B) × (Addr b B → Bool)), (P.card : ℝ) ≤ Real.exp D ∧
    ∀ (Y : Word b → Bool), ∀ x ∈ cubeOf (freeBits π R) X,
      (fiber C (HubOf H) (cubeOf (freeBits π R) X) Y x,
        fun x' => decide (x' ∈ fiber C (HubOf H) (cubeOf (freeBits π R) X) Y x) && C.eval (Y, x')) ∈ P

def Valid (q : ℕ) : Prop :=
  ∀ H : Finset ℕ, H ⊆ range (C.width 1) → ∀ (π : PA b B) (X : Addr b B), π.Agrees X →
    ∀ R : Finset (Fin B), Paths C H π X R
      (C.outputCost + Real.log (q + 2) + (freeBits π R).card * Real.log 2 +
        H.card * Real.log 2 + ∑ e ∈ liveWires C π R, cost C a d H e)

theorem cube_paths (Hs : Finset ℕ) (π : PA b B) (X : Addr b B)
    (R : Finset (Fin B))
    {δ lam m D μ H : ℝ} (hμ : 0 < μ) (hδ : 0 ≤ δ) (hlam : 0 < lam) (hm0 : 0 < m)
    (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (hk1 : μ / 4 ≤ ((freeRows (freeBits π R)).card : ℝ))
    (hk2 : ((freeRows (freeBits π R)).card : ℝ) ≤ 3 * μ)
    (hpool : ∀ a : Word b, ∑ i ∈ freeRows (freeBits π R), rowLaw (freeBits π R) X i a ≤
      (1 + δ) * (freeRows (freeBits π R)).card / 2 ^ b)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * μ))
    (hH : (hubTotal C (HubOf Hs) : ℝ) ≤ H) (hp : Paths C Hs π X R D) :
    cubeCorr C (freeBits π R) X ≤
      Real.exp (H * Real.log 2 + μ / 4 * Real.log m
        + 18 * μ ^ 2 * Real.log 2 / (lam * m * 2 ^ b) * (1 + 2 / (lam * m))) := by
  have hk0 : (0 : ℝ) < ((freeRows (freeBits π R)).card : ℝ) := by linarith
  have hne : (freeRows (freeBits π R)).Nonempty :=
    Finset.card_pos.1 (by exact_mod_cast hk0)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hθ' : 4 ≤ lam * m * 2 ^ b / ((freeRows (freeBits π R)).card : ℝ) := by
    refine hθ.trans ?_
    gcongr
  have e3 : (2 : ℝ) ^ hubTotal C (HubOf Hs) ≤ Real.exp (H * Real.log 2) := by
    rw [Depth4.pow_eq_exp (by norm_num)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hH hlog2)
  obtain ⟨P, hcard, hmem⟩ := hp
  have h := CubeBound.corr_le_of_family C _ X (HubOf Hs) hne P hmem hlam hm0 hm1 hδ hD0 hpool hD hθ' hcard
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

theorem price_core
    (hB : 0 < B) (price : PinIx C → ℝ) (hprice : ∀ e, 0 ≤ price e) (Hs : Finset ℕ)
    (r r₀ t : ℕ) (hr₀ : r₀ < b)
    {δ lam m D P H : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hlam : 0 < lam) (hm0 : 0 < m)
    (hm1 : m ≤ 1) (hD0 : 0 ≤ D)
    (ht : (t : ℝ) ≤ δ * (r₀ + 1) * B / 32)
    (hD : D ≤ 2 ^ b * (Real.log 2 - Real.exp (-2 * lam) - lam * (1 + δ - m)))
    (hθ : 4 ≤ lam * m * 2 ^ b / (3 * ((B : ℝ) / 2 ^ r)))
    (hP : ∑ e, price e ≤ P)
    (hH : (hubTotal C (HubOf Hs) : ℝ) ≤ H)
    (hbook : ∀ (π : PA b B) (R : Finset (Fin B)),
      (∀ i j, π i j = none → load (wireKills C) price π i j < 1) →
      ((freeBits π R).card : ℝ) ≤ 3 * ((B : ℝ) / 2 ^ r) * b →
      ∀ X, π.Agrees X → Paths C Hs π X R D) :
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
      obtain ⟨P', hcard, hmem⟩ := hbook _ _ hload hF X (Strategy.agrees_run _ X (B * b))
      exact cube_paths C Hs _ X _ hμ hδ.le hlam hm0 hm1 hD0 hk1 hk2 hpool hD hθ hH
        ⟨P', hcard, hmem⟩)
  linarith

end
end SelectiveLookup.Thm2.Prices

#print axioms SelectiveLookup.Thm2.Prices.price_core
#print axioms SelectiveLookup.Thm2.Prices.live_cost
