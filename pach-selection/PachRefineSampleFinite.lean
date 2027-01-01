module

public import PachRefineSampleDraw
public import PachRefineSampleTrim

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Finset Matrix MeasureTheory WithLp Real
attribute [local instance] Stable.fin Stable.ne
variable {d : ℕ} {Ω : Fin d → Type} [∀ i, Fintype (Ω i)]
  {X : ∀ i, Ω i → Vec d} {p : ∀ i, Ω i → ℝ} {r : ℝ}
  (P : ∀ i, Pack (X i) (p i) r)
  {a b c α ε W E V G f : ℝ}

theorem finite_retention (n : ℕ) (hd : 4 ≤ (d:ℝ)) (hb : 0 < b) (gap : b < a) (cap : a ≤ 1)
    (large : 2 ≤ r*d) (small : r ≤ 1) (positive : 0 < V) (vol : ∀ i : Fin d, V ≤ volume.real (domain i b a))
    (trim : Trim d a b c ((d:ℝ)^(-3:ℤ)) ε) (paid : 4*(d:ℝ)^13 ≤ 2^n)
    (hp : ∀ i j, 0 ≤ p i j) (hs : ∀ i, ∑ j, p i j = 1)
    (unit : ∀ i j, ‖toLp 2 (X i j)‖ = 1) (det : ∀ J, (matrix X J).det ≠ 0)
    (ρ : ∀ i, (P i).I → ℝ) (mix : law ρ)
    (bound : exp (2*(paidLog (fun i => (P i).y) (4*r) f+G)) ≤ mixed (average (fun i => (P i).Q) ρ))
    (scale : ∀ i, 0 < floorRadius (fun i => (P i).y) (4*r) f i) (upper : ∀ i, floorRadius (fun i => (P i).y) (4*r) f i ≤ 2)
    (row : ∀ i, (floorRadius (fun i => (P i).y) (4*r) f i)⁻¹ ≤ (d:ℝ))
    (energy : ∑ i, ((floorRadius (fun i => (P i).y) (4*r) f i)⁻¹)^2 ≤ E)
    (hw : 0 ≤ W) (size : 4*budget n d a E ≤ W*(r^2/d)) (hα : 0 < α)
    (price : totalBill d V (ballKappa d) α W ≤ exp G) :
    ∃ T : ∀ i, Finset (Ω i), (∀ i, α/2 ≤ ∑ j ∈ T i, p i j) ∧ HasCommonRay X T := by
  let s := floorRadius (fun i => (P i).y) (4*r) f
  let H := shiftedPrice d a b
  let B := fun i => densityCost d r (s i)
  have dp : 0 < (d:ℝ) := by linarith
  have rp : 0 < r := pos_of_mul_pos_left (by linarith : 0 < r*d) dp.le
  have hn : 0 < d := Nat.cast_pos.mp dp
  have hq (i : Fin d) : IsCompact (domain i b a) := slice_compact
  have box (i : Fin d) (z) (hz : z ∈ domain i b a) := domain_box i hb.le gap.le hz
  have charge (i) (l : (P i).I) : 2*d*√((d:ℝ)^12)*B i*H i*
      ((d:ℝ)*(α*volume.real (tubes P s W i l))) ≤ exp G := by
    refine (bill_envelope (positive.trans_le (vol i)) hn rp (scale i) hα hw large
      ((P i).center_norm small (unit i) l)).trans ?_
    exact (bill_mono hn positive (vol i) hα).trans price
  have density (i l j) : (P i).ν l j ≤ B i*p i j := original_density (P i) hn rp (hp i)
    (stable_volume P (by linarith) large small unit i f) l j
  obtain ⟨S⟩ := build_draw P unit n hd hb gap cap large small scale upper row energy paid hw size α
  have low := packMix_scale P ρ scale bound
  refine S.retain hn hp mix scale det trim hα hq box ((pow_pos (exp_pos G) 2).trans_le low) ?_
  exact S.risk_sum hp hs mix (scaled_det scale det) trim.ha trim.hb hα low hq box
    (fun _ _ => envelope_compact _ _ _ _) (fun _ _ => envelope_convex _ _ _ _)
    (fun _ _ => envelope_zero _ rp hw) (fun _ => by unfold shiftedPrice shiftCost; positivity)
    (fun i => by have := scale i; unfold B densityCost s; positivity) density charge

end PachSelection.Refine
