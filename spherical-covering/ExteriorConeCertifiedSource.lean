module

public import ExteriorConePhysicalError
public import ExteriorConeSlabMass

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
open Slab Real Laurent.Z Set

/-- Interfaces of the strip-local witness files. The moment certificate is
shared across strips; the field witness also includes the two seed scalars. -/
structure Calibrated (s : Strip) (f : FieldPack) (one radius : Field) : Prop where
  fields : ∀ {n : ℕ} {K : ℝ} {u : ℂ}, s.Covers n K → ‖u‖ = 1 →
    u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) → f.Correct u (xCoord s (√K)) (degree s)
      (L s n K) (√K) (1/n) (C16.H s n K) (C16.C s n K) (C16.B s n K)
  constant : ∀ {n : ℕ} {K : ℝ} {u : ℂ}, s.Covers n K → ‖u‖ = 1 →
    u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) → one.Correct u (xCoord s (√K)) 1
  radial : ∀ {n : ℕ} {K : ℝ} {u : ℂ}, s.Covers n K → ‖u‖ = 1 →
    u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) → radius.Correct u (xCoord s (√K)) (√K)

def MomentPack.Checked (m : MomentPack) (s : Strip) (d : Bank) : Prop :=
  ∀ {u : ℂ} {τ : ℝ} (v : Bank.Decodes d 80 319 u), ‖u‖ = 1 →
    u+u⁻¹ = 2*((82*τ-1:ℝ):ℂ) → ∀ a, m.Correct u a (degree s) v.G v.M v.Q v.Y

def Targets.Checked (t : Targets) (s : Strip) (b : SweepTables) : Prop :=
  ∀ {u v : ℂ} {X T : ℝ} {z : Values}, ‖u‖ = 1 → ‖v‖ = 1 →
    v+v⁻¹ = 2*((2*T-1:ℝ):ℂ) → Reads b u v X z → t.Correct (degree s) u X T z

theorem Prices.matches_source {s : Strip} {f : FieldPack} {one radius : Field} {m : MomentPack}
    {t : Targets} {d : Bank} {b : SweepTables} (h : Prices s f one radius m t)
    (fields : Calibrated s f one radius) (moments : m.Checked s d) (targets : t.Checked s b)
    (hw : Mass.error s b.M b.V b.G b.W ≤ 0.00001) : Middle.Matches d s b := by
  intro n K hs u v hu hv he a T x hT ht hx hne z hz side
  have hR := (coords hs).1
  have hp := Middle.sweep_point hs hT hx hne
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hτ : 1/(n:ℝ) ∈ Icc (0:ℝ) (1/41) :=
    ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hs.1⟩
  exact h.source ⟨hu,hR,hp.ha,hx,hp.hne,hT⟩ (fields.fields hs hu he)
    (fields.constant hs hu he) (fields.radial hs hu he) (moments a hu he _)
    (targets hu hv ht hz) (hz.W_error hu hv he hR hx hτ hw) side

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Contraction
