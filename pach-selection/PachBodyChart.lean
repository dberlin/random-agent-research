module

public import PachUpperRow
public import PachUpperSimplex

@[expose] public section
noncomputable section
namespace PachSelection.BodyCone
open MeasureTheory Matrix Finset ConeRow
variable {k : ℕ} (x : Fin (k+1) → EuclideanSpace ℝ (Fin k))

lemma augmented_ne (hx : AffineIndependent ℝ x) : (ballAugment x).det ≠ 0 := by
  intro he
  obtain ⟨a,ha,h⟩ := exists_vecMul_eq_zero_iff.mpr he
  rw [vecMul_eq_sum] at h
  have hs : ∑ i, a i = 0 := by simpa using congrFun h 0
  have hz : univ.weightedVSub x a = 0 := by
    rw [weightedVSub_eq_linear_combination univ (p := x) hs]
    ext j
    simpa [WithLp.ofLp_sum] using congrFun h j.succ
  have hc := (affineIndependent_iff_of_fintype ℝ x).mp hx a hs hz
  exact ha (funext hc)

def chart (x : Fin (k+1) → EuclideanSpace ℝ (Fin k)) (i : Fin (k+1))
    (p : EuclideanSpace ℝ (Fin k)) (u : Fin k → ℝ) : EuclideanSpace ℝ (Fin k) :=
  p + ConeRow.liftEdges x i u

/-- The same edge determinant is the Jacobian for every vertex and
translation, even when applied to a singular comparison simplex. -/
lemma chart_volume (i : Fin (k+1)) (p : EuclideanSpace ℝ (Fin k)) (Q : Set (Fin k → ℝ)) :
    volume.real (chart x i p '' Q) = |(ballAugment x).det| * volume.real Q := by
  have he : (fun y => p+y) ⁻¹' (chart x i p '' Q) =
      WithLp.ofLp ⁻¹' ((edges x i).toLin' '' Q) := by
    ext y
    simp only [Set.mem_preimage,Set.mem_image,chart,add_right_inj]
    exact exists_congr fun u => and_congr_right fun _ =>
      ⟨fun h => congrArg WithLp.ofLp h,fun h => congrArg (WithLp.toLp 2) h⟩
  unfold Measure.real
  rw [← measure_preimage_add volume p,he,
    (PiLp.volume_preserving_ofLp (Fin k)).measure_preimage_emb
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toHomeomorph.measurableEmbedding,
    Measure.addHaar_image_linearMap,LinearMap.det_toLin',edges_det,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]

lemma combination (i : Fin (k+1)) (a : Fin (k+1) → ℝ) (ha : ∑ j, a j = 1) :
    chart x i (x i) (fun j => a (i.succAbove j)) = ∑ j, a j • x j := by
  rw [chart,← liftEdges_row]
  simp only [smul_sub,sum_sub_distrib,← sum_smul,ha,one_smul]
  abel

lemma hull_chart (i : Fin (k+1)) : convexHull ℝ (Set.range x) =
    chart x i (x i) '' {u : Fin k → ℝ | (∀ j, 0 ≤ u j) ∧ ∑ j, u j ≤ 1} := by
  ext y
  constructor
  · intro hy
    rw [convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s,a,hp,hs,he⟩ := hy
    rw [Finset.affineCombination_eq_linear_combination s x a hs] at he
    let w (j : Fin (k+1)) := if j ∈ s then a j else 0
    have hw (j : Fin (k+1)) : 0 ≤ w j := by unfold w; split; exact hp _ ‹_›; exact le_rfl
    have hw' : ∑ j, w j = 1 := by
      simpa only [w,← sum_filter,filter_mem_eq_inter,univ_inter] using hs
    refine ⟨fun j => w (i.succAbove j),⟨fun j => hw _,?_⟩,?_⟩
    · have h := hw'
      rw [Fin.sum_univ_succAbove _ i] at h
      linarith only [h,hw i]
    · rw [combination x i w hw']
      simp only [w,ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter,he]
  · rintro ⟨u,⟨hu,h₁⟩,rfl⟩
    let w : Fin (k+1) → ℝ := Fin.insertNth (α := fun _ : Fin (k+1) => ℝ) i (1-∑ j, u j) u
    have hw (j : Fin (k+1)) : 0 ≤ w j := by
      by_cases h : j = i
      · subst j; simpa [w] using sub_nonneg.mpr h₁
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
        simpa [w] using hu l
    have hw' : ∑ j, w j = 1 := by rw [Fin.sum_univ_succAbove _ i]; simp [w]
    apply mem_convexHull_of_exists_fintype w x hw hw' (fun j => Set.mem_range_self _)
    simpa [w] using (combination x i w hw').symm

/-- Ordinary ambient Lebesgue volume of the actual convex hull, divided
by no hidden normalization. This also proves continuity at flat tuples. -/
theorem hull_volume : volume.real (convexHull ℝ (Set.range x)) =
    |(ballAugment x).det|/(k.factorial:ℝ) := by
  rw [hull_chart x 0,chart_volume,coeff_simplex_volume,mul_one_div]

end PachSelection.BodyCone
