module

public import ExteriorLaurentOutput
public import ExteriorLaurentRows
public import ExteriorLaurentSeed
public import ExteriorLaurentWitness

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent

/-- Each row is a separate closed arithmetic obligation. Neither the
witness nor its checking conditions depend on the dimension or radius. -/
structure Replay (s : Strip) (u : Witness) (stride w : ℕ) : Prop where
  valid : u.Valid stride w
  base : seeds s (u.input stride w)
  y : ∀ k < degree s+1, checkY s (u.input stride w) k
  q : ∀ k < degree s, checkQ s (u.input stride w) k
  final : output s (u.input stride w)

variable {s : Strip} {u : Witness} {stride w n : ℕ} {K : ℝ}

theorem Replay.bounds (h : Replay s u stride w) (hs : s.Covers n K) : Bounds s n K := by
  obtain ⟨x,y,g⟩ := exists_grid hs
  obtain ⟨a,ha⟩ := h.valid.rep g.hx g.hy
  have hsmooth := ha.smooth g.hx g.hy
  have hr : checkRows s (u.input stride w) := by
    simp only [checkRows,Bool.and_eq_true,List.all_eq_true,List.mem_range]
    exact ⟨h.y,h.q⟩
  exact JetAssembly.bounds hs (seeds_sound hs g ha h.base) (rows_sound hs g ha hsmooth hr)
    (output_sound g ha hsmooth h.final)

/-- After the three finite residual certificates, only the root cost and
cone inequalities are left on the calibrated exterior. -/
theorem tests {data : Strip → Witness} (hr : ∀ s, Replay s (data s) stride w)
    (h : ∀ (s : Strip) (hs : s.Covers n K), ∀ t, t ∈ SignedTangent.band n → 0 < t →
      SignedTangent.H n t = K*SignedTangent.L n t → FieldCost.Test s (1/n) t ∧ Cones hs t) :
    Tests n K := fun s hs => ⟨(hr s).bounds hs,h s hs⟩

end SphericalCovering.AngularLoss.Exterior.C16.Laurent
