module

public import ExteriorConeSeedCheck
public import ExteriorLaurentGrid

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z.Bank
open Cone Set

structure Inputs (d : Bank) : Prop where
  rows : d.Checked 80 319
  mass : ∃ r, Cone.Seed.check .mass r d.M = true
  retained : ∃ r, ∃ v : Sample, d.q 80 319 1 0 = v.plane 80 319 ∧ Cone.Seed.check .retained r v = true
  guide : ∃ r, Cone.Seed.check .guide r d.G = true

variable {s : Strip} {d : Bank} {n : ℕ} {K T x : ℝ} {u : ℂ}

lemma Inputs.seeds (h : Inputs d) (v : Decodes d 80 319 u) (hu : ‖u‖ = 1)
    (he : u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ)) (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ axis n K T) :
    v.Seeds n (axis n K T) x := by
  have ha : axis n K T ∈ Icc (-2.25:ℝ) 3.25 :=
    ⟨(by norm_num : (-2.25:ℝ) ≤ 0).trans (axis_band hs hT).1,
      (le_abs_self _).trans (Hermite.domain_of_covers hs hT hx).center⟩
  obtain ⟨_,hm⟩ := h.mass
  obtain ⟨_,_,eq,hq⟩ := h.retained
  obtain ⟨_,hg⟩ := h.guide
  have hv := v.q 1 0
  rw [eq] at hv
  constructor
  · rw [← Seed.decoded hu he hm v.mass ha hx hne]
    exact (Seed.accuracy hu he hm).M_error hs hT hx hne
  · rw [← Seed.decoded hu he hq hv ha hx hne]
    exact (Seed.accuracy hu he hq).N_error hs hT hx hne
  · rw [← Seed.decoded hu he hg v.guide ha hx hne]
    exact (Seed.accuracy hu he hg).G_error hs hT hx hne

/-- Separate the two choices of the signed weight. Zero uses the positive branch. -/
def Output (d : Bank) (s : Strip) (n : ℕ) (K : ℝ) (positive : Bool) : Prop :=
  ∀ u : ℂ, ‖u‖ = 1 → u+u⁻¹ = 2*((82*(1/n)-1:ℝ):ℂ) →
    ∀ v : Decodes d 80 319 u, ∀ T ∈ Icc (0:ℝ) 1, ∀ x ∈ Icc (left s) (rightCut s),
      (positive = true ↔ 0 ≤ x) → x ≠ axis n K T → (v.model n K T x).Safe s n K T (axis n K T) x

theorem Inputs.compact (h : Inputs d) (hs : s.Covers n K)
    (neg : d.Output s n K false) (pos : d.Output s n K true) : Compact s n K := by
  obtain ⟨_,u,g⟩ := exists_grid hs
  let v := h.rows.source.decode u
  intro T hT x hx hne
  have hd := middle_domain hx
  have hseed := h.seeds v g.hy g.y_eq hs hT hd hne
  refine (v.valid h.rows g.hy g.y_eq hs hT hd hne hseed ?_).check hs hT hd hne
  by_cases he : 0 ≤ x
  · exact pos u g.hy g.y_eq v T hT x hx (by simp [he]) hne
  · exact neg u g.hy g.y_eq v T hT x hx (by simp [he]) hne

end SphericalCovering.AngularLoss.Exterior.C16.Laurent.Z.Bank
