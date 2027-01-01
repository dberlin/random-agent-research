module

public import FaceCenteredChart
public import PachConeVolume
public import PachGaussianDirection
public import PachSphericalContinuity

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection MeasureTheory ProbabilityTheory Matrix Orthant Real Finset WithLp Metric
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)

def directions (C : Cone m) : Set (ι → ℝ) := {x | toLp 2 x ∈ C}

lemma directions_radial (C : Cone m) : radialSet (directions C) := by
  intro r hr x
  change r • (toLp 2 x : V (m+1)) ∈ C ↔ _
  constructor
  · intro h
    have he := C.smul_mem (inv_nonneg.mpr hr.le) h
    rwa [inv_smul_smul₀ hr.ne'] at he
  · exact fun h => C.smul_mem hr.le h

lemma volume_cap_angle (C : Cone m) :
    volume.real (cap (directions C)) = angle C * ballKappa (m+1) := by
  have hb := (ballKappa_pos (Nat.succ_pos m)).ne'
  rw [angle,div_mul_cancel₀ _ hb]
  have hoff : ∀ᵐ x : V (m+1) ∂volume, x ∉ sphere 0 1 := by
    rw [ae_iff]
    simpa only [not_not,Set.ofPred_mem_eq] using
      Measure.addHaar_sphere_of_ne_zero (volume : Measure (V (m+1))) 0 one_ne_zero
  have h := (PiLp.volume_preserving_ofLp ι).measure_preimage_emb
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => ℝ)).toHomeomorph.measurableEmbedding
    (cap (directions C))
  rw [measureReal_def,← h]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [hoff] with x hx
  rw [mem_sphere,dist_zero_right] at hx
  change (x ∈ C ∧ x.ofLp ⬝ᵥ x.ofLp < 1) ↔ x ∈ closedBall (0:V (m+1)) 1 ∩ (C : Set (V (m+1)))
  have he : x.ofLp ⬝ᵥ x.ofLp = ‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  rw [he,Set.mem_inter_iff,mem_closedBall,dist_zero_right,and_comm]
  exact and_congr ⟨fun h => by nlinarith [norm_nonneg x],fun h => by
    nlinarith [lt_of_le_of_ne h hx,norm_nonneg x]⟩ Iff.rfl

lemma directions_angle {C : Cone m} (hc : MeasurableSet (directions C)) :
    (iid ι).real (directions C) = angle C := by
  have _ : IsProbabilityMeasure (iid ι) := by unfold iid; infer_instance
  obtain ⟨c,_,h⟩ := cone_volume ι
  have hU : directions (⊤ : Cone m) = Set.univ := by ext; simp [directions]
  have ht := h (directions (⊤ : Cone m)) (by rw [hU]; exact MeasurableSet.univ) (directions_radial _)
  rw [volume_cap_angle,hU,probReal_univ] at ht
  have hball : volume.real (closedBall (0:V (m+1)) 1) = ballKappa (m+1) := by
    simp only [ballKappa,Measure.real,Measure.addHaar_closedBall_eq_addHaar_ball]
  have htop : angle (⊤ : Cone m) = 1 := by
    simp [angle,clipped,hball,(ballKappa_pos (Nat.succ_pos m)).ne']
  rw [htop,one_mul] at ht
  rw [h _ hc (directions_radial _),volume_cap_angle,mul_left_comm,← ht,mul_one]

lemma directions_dual (v : ι → V (m+1)) :
    directions (dual (PointedCone.hull ℝ (Set.range v))) = {x | ∀ i, 0 ≤ (v i).ofLp ⬝ᵥ x} := by
  ext x
  rw [directions,Set.mem_ofPred_eq,dual,PointedCone.dual_hull,PointedCone.mem_dual]
  simp only [Set.forall_mem_range,Set.mem_ofPred_eq]
  exact forall_congr' fun i => by
    change 0 ≤ ⟪v i,toLp 2 x⟫ ↔ _
    rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,ofLp_toLp]

lemma directions_measurable (v : ι → V (m+1)) :
    MeasurableSet (directions (dual (PointedCone.hull ℝ (Set.range v)))) := by
  rw [directions_dual]
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun i => (isClosed_le continuous_const
    (show Continuous (fun x : ι → ℝ => (v i).ofLp ⬝ᵥ x) by unfold dotProduct; fun_prop)).measurableSet

variable {κ : Type} [DecidableEq κ] {I : Finset κ} {A : ArrayOn κ}

lemma projection_angle (ha : Positive I A) (e : ↥I ≃ ι) (v : ι → V (m+1))
    (hv : ∀ i, v i ≠ 0) (he : ∀ i j, normalGram v (e i) (e j) = A i.val j.val) :
    probability I A = angle (dual (PointedCone.hull ℝ (Set.range v))) := by
  let U : Matrix (↥I) ι ℝ := Matrix.of fun i => (v (e i)).ofLp
  have hU : U * Uᵀ = block I A := by
    ext i j
    change (v (e i)).ofLp ⬝ᵥ (v (e j)).ofLp = A i.val j.val
    rw [← he,normalGram,Matrix.of_apply,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  have hm := directions_measurable v
  have hf : Measurable (fun y : V (m+1) => positiveMask (U *ᵥ y.ofLp)) :=
    (positiveMask_measurable _).comp
      (show Measurable (fun y : V (m+1) => U *ᵥ y.ofLp) from
        (U.toLin'.continuous_of_finiteDimensional.comp
          (PiLp.continuous_ofLp 2 (fun _ : ι => ℝ))).measurable)
  rw [← projection_probability ha hU,← map_pi_eq_stdGaussian,
    integral_map (by fun_prop) hf.aestronglyMeasurable,← directions_angle hm,← integral_indicator_one hm]
  apply integral_congr_ae
  have hn (i : ι) : (v i).ofLp ≠ 0 := fun h => hv i (congrArg (toLp 2) h)
  have hne : ∀ᵐ x ∂iid ι, ∀ i, (v i).ofLp ⬝ᵥ x ≠ 0 :=
    ae_all_iff.mpr fun i => Spherical.row_nonzero_ae _ (hn i)
  filter_upwards [hne] with x hx
  rw [directions_dual]
  by_cases h : ∀ i, 0 ≤ (v i).ofLp ⬝ᵥ x
  · rw [Set.indicator_of_mem (show x ∈ {x | ∀ i, 0 ≤ (v i).ofLp ⬝ᵥ x} from h)]
    exact prod_eq_one fun i _ => ite_eq_left ((h (e i)).lt_of_ne (hx _).symm)
  · rw [Set.indicator_of_notMem (show x ∉ {x | ∀ i, 0 ≤ (v i).ofLp ⬝ᵥ x} from h)]
    push Not at h
    obtain ⟨j,hj⟩ := h
    obtain ⟨i,rfl⟩ := e.surjective j
    exact prod_eq_zero (mem_univ i) (ite_eq_right hj.le.not_gt)

end PachSelection.PolarComparison
