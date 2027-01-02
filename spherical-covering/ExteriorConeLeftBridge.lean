module

public import ExteriorConeEnvCheck
public import ExteriorConeCornerCheck
public import ExteriorConeCellPrice
public import ExteriorConeDiagonal
public import ExteriorConeRealize

public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
open Set

variable {s : Strip} {n k : ℕ} {K t T : ℝ} {b : Box}

/-- The two rational tests provide the left-tail certificate for the actual
corrected fields, after restricting the corner bounds to the true rectangle. -/
noncomputable def checked (hs : s.Covers n K) (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hb : Bounds s n K)
    (hT : T ∈ Icc (0:ℝ) 1) (cell : Cell s k K) (r : Realizes s n K (actual hs t) b)
    (w : Witness) (henv : envCheck s k b w = true) (hcorn : cornerCheck s k b w = true) :
    LeftCheck hs t T := by
  have hg := (diagonal_bounds hs ht ht₀ he hb hT).2.1
  obtain ⟨hL,henvelope,htilt⟩ := env_sound hs cell r hg henv
  obtain ⟨_,_,hm,hp,hcd,hd⟩ := of_decide_eq_true
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp henv).1).1
  have hc := corner_sound hs cell r hg hL hm hp hcd hd hcorn
  exact ⟨w.d,w.Bm,w.Bp,w.Cm,w.Cp,w.Cd,henvelope,htilt,fun u hu => cell.corners u (hc u hu)⟩

end SphericalCovering.AngularLoss.Exterior.C16.Cone.Left
