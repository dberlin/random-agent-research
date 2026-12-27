module

public import PachUpperBall

@[expose] public section

namespace PachSelection

open MeasureTheory Matrix Finset

variable {k : ℕ}

/-- The tangent cone at vertex `i`, translated to apex `p`. -/
def ballCone (x : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (i : Fin (k+1))
    (p : EuclideanSpace ℝ (Fin k)) :=
  {z | ∃ t : Fin (k+1) → ℝ, (∀ j, 0 ≤ t j) ∧ z = p + ∑ j, t j • (x j - x i)}

noncomputable def ballConeVolume (x : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (i : Fin (k+1))
    (p : EuclideanSpace ℝ (Fin k)) :=
  volume.real (Metric.closedBall 0 1 ∩ ballCone x i p)

namespace ConeRow

variable (x : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (i : Fin (k+1))
    (p : EuclideanSpace ℝ (Fin k))

noncomputable def edges : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun l j => (x (i.succAbove j) - x i) l

theorem edges_det : |(edges x i).det| = |(ballAugment x).det| := by
  rw [← ballAugment_det_sub x (x i), det_succ_row _ i, sum_eq_single (0 : Fin (k+1))]
  · have he : (ballAugment (fun j => x j - x i)).submatrix i.succAbove
        (Fin.succAbove (0 : Fin (k+1))) = (edges x i)ᵀ := by
      ext a b
      rw [Fin.succAbove_zero]
      rfl
    rw [he, det_transpose, abs_mul, abs_mul, abs_pow]
    simp
  · intro j _ hj
    cases j using Fin.cases with
    | zero => contradiction
    | succ j => simp
  · simp

noncomputable def liftEdges : (Fin k → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm.toLinearEquiv.toLinearMap.comp
    (edges x i).toLin'

theorem liftEdges_apply (u : Fin k → ℝ) :
    liftEdges x i u = ∑ j, u j • (x (i.succAbove j) - x i) := by
  ext l
  change ((edges x i).toLin' u) l = _
  simp [toLin'_apply, mulVec, dotProduct, edges, WithLp.ofLp_sum, Finset.sum_apply, mul_comm]

theorem liftEdges_row (t : Fin (k+1) → ℝ) :
    ∑ j, t j • (x j - x i) = liftEdges x i (fun j => t (i.succAbove j)) := by
  rw [Fin.sum_univ_succAbove _ i, liftEdges_apply]
  simp

noncomputable def domain := Set.Ici (0 : Fin k → ℝ) ∩
  (liftEdges x i ⁻¹' Metric.closedBall (-p) 1)

theorem mem_domain (u : Fin k → ℝ) : u ∈ domain x i p ↔
    (∀ j, 0 ≤ u j) ∧ ‖p + liftEdges x i u‖ ≤ 1 := by
  simp only [domain, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Metric.mem_closedBall,
    dist_eq_norm, sub_neg_eq_add, add_comm _ p]
  rfl

theorem domain_compact (hx : (ballAugment x).det ≠ 0) : IsCompact (domain x i p) := by
  have hd : LinearMap.det (edges x i).toLin' ≠ 0 := by
    rw [LinearMap.det_toLin', ← abs_ne_zero, edges_det, abs_ne_zero]
    exact hx
  let e := ((edges x i).toLin'.equivOfDetNeZero hd).toContinuousLinearEquiv.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).symm
  exact (e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall (-p) 1)).inter_left
    isClosed_Ici

theorem domain_convex : Convex ℝ (domain x i p) :=
  (convex_Ici _).inter ((convex_closedBall (-p) 1).linear_preimage (liftEdges x i))

theorem domain_volume : ballConeVolume x i p =
    |(ballAugment x).det| * volume.real (domain x i p) := by
  have he : (fun y => p + y) ⁻¹' (Metric.closedBall 0 1 ∩ ballCone x i p) =
      WithLp.ofLp ⁻¹' ((edges x i).toLin' '' domain x i p) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
      ballCone, Set.mem_ofPred_eq, add_right_inj, Set.mem_image]
    constructor
    · rintro ⟨hy, t, ht, rfl⟩
      rw [liftEdges_row] at hy ⊢
      exact ⟨_, (mem_domain x i p _).mpr ⟨fun _ => ht _, hy⟩, rfl⟩
    · rintro ⟨u, hu, he⟩
      have hy : liftEdges x i u = y := congrArg (WithLp.toLp 2) he
      obtain ⟨hn, hb⟩ := (mem_domain x i p u).mp hu
      rw [← hy]
      refine ⟨hb, i.insertNth 0 u, ?_, ?_⟩
      · intro j
        by_cases hj : j = i
        · subst j; simp
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
          simpa using hn l
      · rw [liftEdges_row]; simp
  unfold ballConeVolume Measure.real
  rw [← measure_preimage_add volume p, he, (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage_emb
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toHomeomorph.measurableEmbedding,
    Measure.addHaar_image_linearMap, LinearMap.det_toLin', edges_det, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

end ConeRow

end PachSelection
