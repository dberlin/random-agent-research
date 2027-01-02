module

public import ExteriorConeLeftReplay
public import ExteriorConeTail
import all ExteriorConeLeftReplay

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set

variable {s : Strip} {n : ℕ} {K t T x : ℝ}

/-- The negative-ray envelope already gives the positive-ray H bounds.
Only these four endpoints of its witness need to be checked in addition. -/
def Left.Witness.fits (s : Strip) (w : Left.Witness) : Prop :=
  -(rightRow s).bMax ≤ w.Bm ∧ (w.Bp:ℝ) ≤ (rightRow s).bMax ∧
  -(rightRow s).cMax ≤ w.Cm ∧ (w.Cp:ℝ) ≤ (rightRow s).cMax

def RightRanges (s : Strip) : Prop :=
  ∀ {n : ℕ} {K t : ℝ} (hs : s.Covers n K), t ∈ SignedTangent.band n → 0 < t →
    SignedTangent.H n t = K*SignedTangent.L n t → Bounds s n K →
    ∀ u ∈ Icc (0:ℝ) 1,
    -(rightRow s).hNeg ≤ (actual hs t).H u ∧ (actual hs t).H u ≤ (rightRow s).hMax ∧
    |(actual hs t).C u| ≤ (rightRow s).cMax ∧ |(actual hs t).b u| ≤ (rightRow s).bMax

theorem Left.certify_both (s : Strip) (p : Left.Net) (hp : p.Valid s)
    (hc : ∀ k < Left.count s, ∃ w : Left.Witness, Left.envCheck s k (p.box s k) w = true ∧
      Left.cornerCheck s k (p.box s k) w = true ∧ w.fits s) :
    Left.Certified s ∧ RightRanges s := by
  constructor
  · refine ⟨p,hp,fun k hk => ?_⟩
    obtain ⟨w,henv,hcorn,_⟩ := hc k hk
    exact ⟨w,henv,hcorn⟩
  intro n K t hs ht ht₀ he hb u hu
  obtain ⟨k,hk⟩ := Left.cover hs
  obtain ⟨w,henv,_,hB,hB',hC,hC'⟩ := hc k hk.index
  have r := Left.realize_net hp (Left.realize hs ht ht₀ he hb hk (Left.mass hs.1))
  have hg := (diagonal_bounds hs ht ht₀ he hb (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)).2.1
  have e := (Left.env_sound hs hk r hg henv).2.1
  exact ⟨(e.h u hu).1,(e.h u hu).2,
    abs_le.mpr ⟨hC.trans (e.c u hu).1,(e.c u hu).2.trans hC'⟩,
    abs_le.mpr ⟨hB.trans (e.b u hu).1,(e.b u hu).2.trans hB'⟩⟩

theorem right_point (hr : RightRanges s) (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n)
    (ht₀ : 0 < t) (he : SignedTangent.H n t = K*SignedTangent.L n t) (h : Bounds s n K)
    (hc : FieldCost.Test s (1/n) t ∧ FieldCost.Upper s (1/n) t)
    (T : ℝ) (hT : T ∈ Icc (0:ℝ) 1) (x : ℝ) (hx : x ∈ SignedTangent.band n) (hx₀ : rightCut s ≤ x)
    (hf : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))) : Point hs t T x := by
  obtain ⟨hF,hg,hj⟩ := diagonal_bounds hs ht ht₀ he h hT
  exact positive_tail hs ht ht₀ he h hc (hr hs ht ht₀ he h) hT hg hF hj hx hx₀ hf

end SphericalCovering.AngularLoss.Exterior.C16.Cone
