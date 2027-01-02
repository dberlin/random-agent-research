module

public import ExteriorConeHalfBudget

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
open Slab SignedControl SignedOutputs Restriction Set

private lemma chain {a b c r t : ℝ} (h : |a-b| ≤ r) (k : |b-c| ≤ t) :
    |a-c| ≤ r+t := (abs_sub_le a b c).trans (add_le_add h k)

private lemma cast_bound {a : ℝ} {q r : ℚ} (h : |a| ≤ (q:ℝ)) (hr : q ≤ r) :
    |a| ≤ (r:ℝ) := h.trans (Rat.cast_le.mpr hr)

private lemma neg_first {a x : ℝ} (hne : x ≠ a) (C : ℝ → ℝ) :
    diffAt a (fun t => -C t) x = -diffAt a C x := by
  simp only [diffAt, ite_eq_right hne]
  ring

variable {s : Strip} {side : Bool} {b : SweepTables} {m : Matrix} {dR dt dT dx : ℕ}
    {head : Net dR dt dT dx} {f : Fees} {e : Errors} {u v : ℂ} {z : Values}
    {R τ T x : ℝ} {p : Tensor.Point} {U C Y M N LG Y₁ : ℝ → ℝ}

local notation "a₀" => (R-1/R)*T/(1-τ)

/-- First restrict the computed mass difference, then transfer through
the sweep and the ordinary source to the actual mass at this point. -/
private lemma mass_first (r : Restricted s side b m head f) (lim : SweepLimit s b)
    (valid : Valid b) (h : Reads b u v (xCoord s R) z) (chart : OnChart s side m u v R τ T x p)
    (H : Backward.Sweep.Point R τ T x (low s*(40/41))) (hr : |xCoord s R| ≤ 1)
    (src : SourceError s side z R τ T x U C Y M N LG) :
    |Hermite.first a₀ x (hermite a₀ x M)| ≤ ((f.D+0.0000001+0.000001:ℚ):ℝ) := by
  have hd := cast_bound (chart.seed_bound h.D) r.D
  have hs := cast_bound (h.D_error H chart.hu chart.hv chart.he chart.ht hr valid) lim.D
  rw [Hermite.first_hermite, ← sub_zero (diffAt a₀ M x), abs_sub_comm]
  push_cast
  rw [← abs_neg (poly z.D x), ← zero_sub] at hd
  exact chain (chain hd hs) src.D

/-- Each channel pays its restriction, sweep (if any) and source error
once. The perturbations use the same decoded functions as the source. -/
theorem source_deviation (r : Restricted s side b m head f) (lim : SweepLimit s b)
    (bu : Budget s side f e) (valid : Valid b) (h : Reads b u v (xCoord s R) z)
    (chart : OnChart s side m u v R τ T x p)
    (H : Backward.Sweep.Point R τ T x (low s*(40/41))) (hr : |xCoord s R| ≤ 1)
    (hR : R ∈ Icc (0:ℝ) (high s)) (hT : T ∈ Icc (0:ℝ) 1) (hτ : τ ∈ Icc (0:ℝ) 1)
    (env : Seed.Envelope a₀ x M N Y₁) (src : SourceError s side z R τ T x U C Y M N LG) :
    Deviation head p (grouped s R τ T x side U (fun t => -C t) Y M N LG Y₁) e := by
  constructor
  · have ha := cast_bound (chart.error head Control.A r.radius r.argument h.A) r.A
    have hs := cast_bound (h.A_error H chart.hu chart.hv chart.he chart.ht hr valid) lim.A
    have hb := (Rat.cast_le (K := ℝ)).mpr bu.A
    push_cast at hb
    refine le_trans (add_le_add (add_le_add ?_
      (grouped_loss_le_sharp s side U (fun t => -C t) Y LG hR hT hτ env.N₂ env.Y₂ env.M₂ env.N₁))
      le_rfl) hb
    change |Tensor.chebSum p (head.headTicks Control.A) -
      (diffAt a₀ (diffAt a₀ U) x + Hermite.first a₀ x (hermite a₀ x (fun t => -C t)))| ≤ _
    rw [Hermite.first_hermite, neg_first H.hne, ← sub_eq_add_neg]
    exact chain (chain ha hs) src.A
  · have hj := cast_bound (chart.error head Control.J r.radius r.argument h.J) r.J
    have hs := cast_bound (h.J_error H chart.hu chart.hv chart.he chart.ht hr valid) lim.J
    have hm := mass_first r lim valid h chart H hr src
    have hb := (Rat.cast_le (K := ℝ)).mpr bu.J
    push_cast at hb
    refine le_trans (add_le_add (add_le_add ?_
      (grouped_charge_le_sharp s side U (fun t => -C t) Y LG hR hm env.Y₁ env.N₀)) le_rfl) hb
    change |Tensor.chebSum p (head.headTicks Control.J) -
      (Hermite.first a₀ x (hermite a₀ x Y) - s.b.theta*(-C x))| ≤ _
    rw [Hermite.first_hermite, mul_neg, sub_neg_eq_add]
    exact chain (chain hj hs) src.J
  · have hv := cast_bound (chart.error head Control.V r.radius r.argument h.V) r.V
    have hb := (Rat.cast_le (K := ℝ)).mpr bu.V
    push_cast at hb
    exact (add_le_add (chain hv src.V) le_rfl).trans hb
  · have hz : Decodes u v (xCoord s R) (if side then b.M else b.W) (if side then z.M else z.W) := by
      split
      · exact h.M
      · exact h.W
    have hw := cast_bound (chart.error head Control.W r.radius r.argument hz) r.W
    have hb := (Rat.cast_le (K := ℝ)).mpr bu.W
    push_cast at hb
    exact (add_le_add (chain hw src.W) le_rfl).trans hb

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Middle
