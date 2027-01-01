module

public import BoxDerivative
public import VolumeCube
public import FacetFirstVariation

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

namespace GaussianOrthoplex

variable {α : Type*} {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

def BoxNormals (u : α → E) (b : OrthonormalBasis (Fin d) ℝ E) (e : Fin d × Bool ≃ α) : Prop :=
  ∀ i p, u (e (i, p)) = if p then -b i else b i

def IsCubePresentation (u : α → E) (h : α → ℝ) : Prop :=
  ∃ (b : OrthonormalBasis (Fin d) ℝ E) (e : Fin d × Bool ≃ α) (L : ℝ),
    BoxNormals u b e ∧ 0 < L ∧ ∀ i, h (e (i, false)) + h (e (i, true)) = L

theorem box_presented_set {u : α → E} {b : OrthonormalBasis (Fin d) ℝ E} {e : Fin d × Bool ≃ α}
    (he : BoxNormals u b e) (h : α → ℝ) :
    polyhedron u h = {x | ∀ i, ⟪b i, x⟫ ∈ Icc (-(h (e (i, true)))) (h (e (i, false)))} := by
  ext x
  constructor
  · intro hx i
    have hp := hx (e (i, false))
    have hn := hx (e (i, true))
    rw [he i false] at hp
    rw [he i true] at hn
    simp only [Bool.false_eq_true, ↓reduceIte, inner_neg_left] at hp hn
    exact ⟨neg_le.mp hn, hp⟩
  · intro hx j
    obtain ⟨⟨i, p⟩, rfl⟩ := e.surjective j
    rw [he]
    cases p
    · exact (hx i).2
    · exact (inner_neg_left _ _).trans_le (neg_le.mpr (hx i).1)

theorem box_presented_volume {u : α → E} {b : OrthonormalBasis (Fin d) ℝ E} {e : Fin d × Bool ≃ α}
    (he : BoxNormals u b e) (h : α → ℝ)
    (hl : ∀ i, 0 < h (e (i, false)) + h (e (i, true))) :
    volume.real (polyhedron u h) = ∏ i, (h (e (i, false)) + h (e (i, true))) := by
  rw [measureReal_def, box_presented_set he h, box_volume, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [sub_neg_eq_add, ENNReal.toReal_ofReal (hl i).le]

theorem box_sides_positive {u : α → E} {b : OrthonormalBasis (Fin d) ℝ E} {e : Fin d × Bool ≃ α}
    (he : BoxNormals u b e) {h : α → ℝ} {x : E} {r : ℝ} (hr : 0 < r)
    (hx : Metric.closedBall x r ⊆ polyhedron u h) (i : Fin d) :
    0 < h (e (i, false)) + h (e (i, true)) := by
  rw [box_presented_set he h] at hx
  have hp : x + r • b i ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le, b.orthonormal.1, mul_one]
  have hn : x + (-r) • b i ∈ Metric.closedBall x r := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_neg,
      Real.norm_of_nonneg hr.le, b.orthonormal.1, mul_one]
  have h₁ := (hx hp i).2
  have h₂ := (hx hn i).1
  rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.1] at h₁ h₂
  linarith only [hr, h₁, h₂]

theorem box_surface [Fintype α] {u : α → E} (hu : ∀ i, ‖u i‖ = 1) (hinj : Function.Injective u)
    {h : α → ℝ} {x : E} {r : ℝ} (hr : 0 < r) (hx : Metric.closedBall x r ⊆ polyhedron u h)
    (hf : volume (polyhedron u h) ≠ ∞) {b : OrthonormalBasis (Fin d) ℝ E} {e : Fin d × Bool ≃ α}
    (he : BoxNormals u b e) :
    let l (i : Fin d) := h (e (i, false)) + h (e (i, true))
    polySurface u h = 2 * (∏ i, l i) * ∑ i, (l i)⁻¹ := by
  intro l
  have hl : ∀ i, 0 < l i := box_sides_positive he hr hx
  have hd := (box_growth_derivative l hl).tendsto_slope_zero_right
  refine tendsto_nhds_unique (polySurface_first_variation hu hinj hr hx hf) (hd.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : 0 < s := hs
  have he' : volume.real (polyhedron u (fun i => h i + s)) = ∏ i, (l i + 2 * s) := by
    rw [box_presented_volume he _ (fun i => by linarith only [hs', box_sides_positive he hr hx i])]
    apply Finset.prod_congr rfl
    intro i _
    unfold l
    ring
  rw [he', box_presented_volume he h hl]
  simp only [zero_add, mul_zero, add_zero, smul_eq_mul, div_eq_inv_mul, l]

end GaussianOrthoplex
