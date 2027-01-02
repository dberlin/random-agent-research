module

public import ExteriorConeProjectionSum
public import ExteriorConeProjectionOps

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
open Ops

variable {s w i j t d : ℕ} {v : ℤ}

/-- Choose the decoded plane once, independently of the evaluation point. -/
def sourceFn (u : ℂ) (d : ℕ) (h : Plane.source w s (2*i+1) (2*j+1) t v) : ℝ → ℝ :=
  expansion (Laurent.source i j t d v : Laurent s w) (Plane.source_plane h).choose u

lemma rep_sourceFn (u : ℂ) (hd : 0 < d) (h : Plane.source w s (2*i+1) (2*j+1) t v) :
    Rep u (Laurent.source i j t d v : Laurent s w) (sourceFn u d h) := by
  obtain ⟨hp,he,hm⟩ := (Plane.source_plane h).choose_spec
  have hmodel : Models (Laurent.source i j t d v : Laurent s w).data
      (Plane.source_plane h).choose := ⟨hp,hm,he.symm⟩
  exact ⟨hd,_,hmodel,fun _ _ hy => expansion_eq hmodel hy⟩

lemma rep_source (u : ℂ) (hd : 0 < d) (h : Plane.source w s (2*i+1) (2*j+1) t v) :
    ∃ f, Rep u (Laurent.source i j t d v : Laurent s w) f :=
  ⟨sourceFn u d h, rep_sourceFn u hd h⟩

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z
