module

public import AngularRootTiltMean
public import AngularRootHull
public import AngularRootPair

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior.Diagonal Exterior.C16.Cone

lemma H_lower {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) : 0.434+0.637*s ≤ value 30 proposal.H s := by
  have h₀ := (field_bounds (x := 0) ⟨le_rfl,zero_le_one⟩).1.1
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,mul_zero,add_zero]; exact h₀
  have hd : Differentiable ℝ (value 30 proposal.H) := by unfold value; fun_prop
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope _ _ h hd.continuous.continuousOn
    (fun y _ => (hd y).hasDerivAt)
  have hz' : z ∈ Icc (0:ℝ) 1 := ⟨hz.1.le,hz.2.le.trans hs.2⟩
  have hl := (le_div_iff₀ (sub_pos.mpr h)).mp ((field_bounds hz').2.2.2.1.1.trans_eq he)
  linarith only [hl,h₀]

/-- Tilted field bounds on the feasible negative tail of the root cell. -/
theorem tilt {T x : ℝ} (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band 46)
    (hx₀ : x ≤ -3.5) (hf : T ≤ √6.5*x/46+√((1-6.5/46)*(1-x^2/46))) :
    0.434 + 0.637*T ≤ zMean 46 x (fun y => value 30 proposal.H (rayS 46 6.5 T x y)) ∧
    zMean 46 x (fun y => value 30 proposal.C (rayS 46 6.5 T x y)) ∈ Icc (-0.176:ℝ) 1.051 := by
  have hn : 3 < (↑(46:ℕ):ℝ) := by norm_num
  obtain ⟨h₁,h₂⟩ := negative_ratio hn hx (by linarith only [hx₀])
  have hz := h₁.trans h₂
  have hS (y : ℝ) (hy : 0 < y) : rayS 46 6.5 T x y ∈ Icc (0:ℝ) 1 :=
    rayS_mem (by norm_num) ht hx hf hy.le
  refine ⟨zMean_ray_lower hn hx hz ht.1 (by norm_num) (value_continuous 30 proposal.H) hS
    (fun _ hs => H_lower hs),?_⟩
  exact zMean_mem hn hx (zero_lt_one.trans_le hz) (.rayS hn hx (value_continuous 30 proposal.C))
    (fun y hy => (field_bounds (hS y hy)).2.1)

end SphericalCovering.AngularLoss.AngularRoot.Cell
