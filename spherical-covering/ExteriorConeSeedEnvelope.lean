module

public import ExteriorConeSeedWeights
public import ExteriorConeSharpAllowance

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
open Laurent Laurent.Z Set

variable {u : ℂ} {a x τ : ℝ} {d : Bank}
local notation "I" => Icc (-2.25:ℝ) 3.25

structure Envelope (a x : ℝ) (M N Y : ℝ → ℝ) : Prop where
  M₂ : |(hermite a x M).d| ≤ 138
  N₀ : |N x| ≤ 38
  N₁ : |Hermite.first a x (hermite a x N)| ≤ 97
  N₂ : |(hermite a x N).d| ≤ 152
  Y₁ : |Hermite.first a x (hermite a x Y)| ≤ 255
  Y₂ : |(hermite a x Y).d| ≤ 438

structure Weights (d : Bank) (m n y : Rows) : Prop where
  mass : check .mass m d.M = true
  retained : ∃ v : Sample, d.q 80 319 1 0 = v.plane 80 319 ∧ check .retained n v = true
  tilted : ((series y : Laurent 80 319) - d.y 80 319 1 0).data.charge = 0
  M₂ : secondCost m ≤ 138
  N₀ : valueCost n ≤ 38
  N₁ : firstCost n ≤ 97
  N₂ : secondCost n ≤ 152
  Y₁ : firstCost y ≤ 255
  Y₂ : secondCost y ≤ 438

theorem Weights.envelope {m n y : Rows} (h : Weights d m n y) (v : Bank.Decodes d 80 319 u)
    (hu : ‖u‖ = 1) (he : u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ)) (hτ : |82*τ-1| ≤ 1)
    (ha : a ∈ I) (hx : x ∈ I) (hne : x ≠ a) : Envelope a x v.M (v.Q 1 0) (v.Y 1 0) := by
  have hm := decoded hu he h.mass v.mass ha hx hne
  obtain ⟨_,eq,hq⟩ := h.retained
  have hv := v.q 1 0
  rw [eq] at hv
  have hn := decoded hu he hq hv ha hx hne
  have hy := (scalarSeries hu he y).rep.hermite_eq (v.y 1 0)
    (by rw [Laurent.charge,h.tilted,Nat.cast_zero,zero_div]) hu ha hx hne
  constructor
  · rw [← hm]
    exact (second_le m hτ ha hx hne).trans (by exact_mod_cast h.M₂)
  · rw [← Hermite.value_hermite a x (v.Q 1 0),← hn,Hermite.value_hermite]
    exact (value_le n hτ hx).trans (by exact_mod_cast h.N₀)
  · rw [← hn,Hermite.first_hermite]
    exact (first_le n hτ ha hx hne).trans (by exact_mod_cast h.N₁)
  · rw [← hn]
    exact (second_le n hτ ha hx hne).trans (by exact_mod_cast h.N₂)
  · rw [← hy,Hermite.first_hermite]
    exact (first_le y hτ ha hx hne).trans (by exact_mod_cast h.Y₁)
  · rw [← hy]
    exact (second_le y hτ ha hx hne).trans (by exact_mod_cast h.Y₂)

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Seed
