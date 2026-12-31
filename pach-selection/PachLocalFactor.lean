module

public import PachLocalMask
public import PachSchur

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Filter Topology Matrix MeasureTheory Real
open scoped MatrixOrder Matrix.Norms.L2Operator
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

lemma sqrt_block (hp : Positive I A) : (CFC.sqrt (block I A)).det ≠ 0 ∧
    CFC.sqrt (block I A) * (CFC.sqrt (block I A))ᵀ = block I A := by
  have h := block_posDef hp
  have hn := h.posSemidef.nonneg
  have hu := (CFC.isUnit_sqrt_iff _ hn).mpr h.isUnit
  have he : (CFC.sqrt (block I A))ᵀ = CFC.sqrt (block I A) := by
    have hs : (CFC.sqrt (block I A))ᴴ = CFC.sqrt (block I A) := (CFC.sqrt_nonneg _).isSelfAdjoint
    simpa using hs
  exact ⟨(Matrix.isUnit_iff_isUnit_det _ |>.mp hu).ne_zero,by rw [he,CFC.sqrt_mul_sqrt_self _ hn]⟩

lemma probability_sqrt (hp : Positive I A) : probability I A = maskIntegral (CFC.sqrt (block I A)) := by
  obtain ⟨hd,he⟩ := sqrt_block hp
  rw [← probability_factor hd he,integral_iid,maskIntegral,← integral_const_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [density_eq]; ring

lemma ratio_pos (hp : Positive I A) : 0 < ratio I A := by
  rw [ratio,probability_sqrt hp]
  exact mul_pos (by positivity) (mask_pos (sqrt_block hp).1)

/-- Gaussian probability is continuous throughout the positive-definite
cone. The canonical square root keeps the driving measure fixed. -/
lemma tendsto_ratio {B : ℕ → ArrayOn ι} (hp : Positive I A) (hb : ∀ k, Positive I (B k))
    (h : Tendsto B atTop (𝓝 A)) : Tendsto (fun k => ratio I (B k)) atTop (𝓝 (ratio I A)) := by
  have hc : Continuous (block I) := continuous_matrix fun i j =>
    (continuous_apply j.val).comp (continuous_apply i.val)
  have ht := (hc.tendsto A).comp h
  have hs : Tendsto (fun k => CFC.sqrt (block I (B k))) atTop (𝓝 (CFC.sqrt (block I A))) := by
    apply (CFC.continuousOn_sqrt (block I A) (block_posDef hp).posSemidef.nonneg).tendsto.comp
    exact tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall fun k => (block_posDef (hb k)).posSemidef.nonneg⟩
  simp only [ratio,probability_sqrt hp,probability_sqrt (hb _)]
  exact ((mask_continuous (sqrt_block hp).1).tendsto.comp hs).const_mul _

lemma factor_pos (hp : Positive I A) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) : 0 < factor I A i j := by
  by_cases hij : i = j
  · rw [factor,ite_eq_left hij]; exact one_pos
  rw [factor,ite_eq_right hij]
  exact div_pos (ratio_pos (conditional_positive hp hi hj hij)) (sqrt_pos.mpr (positive_pair_det hp hi hj hij))

lemma tendsto_factor {B : ℕ → ArrayOn ι} (hp : Positive I A) (hb : ∀ k, Positive I (B k))
    (h : Tendsto B atTop (𝓝 A)) {i j : ι} (hi : i ∈ I) (hj : j ∈ I) :
    Tendsto (fun k => factor I (B k) i j) atTop (𝓝 (factor I A i j)) := by
  by_cases hij : i = j
  · simp only [factor,ite_eq_left hij]; exact tendsto_const_nhds
  have hd := positive_pair_det hp hi hj hij
  have hc : ContinuousAt (fun M : ArrayOn ι => conditional M i j) A := by
    have hne : A i i*A j j - A i j^2 ≠ 0 := hd.ne'
    have entry (k l : ι) : ContinuousAt (fun M : ArrayOn ι => M k l) A :=
      ((continuous_apply l).comp (continuous_apply k)).continuousAt
    refine continuousAt_pi' fun k => continuousAt_pi' fun l => ?_
    unfold conditional correction pairDet
    have left := ((entry j j).mul (entry k i)).sub ((entry i j).mul (entry k j))
    have right := ((entry i i).mul (entry k j)).sub ((entry i j).mul (entry k i))
    have numerator := (left.mul (entry l i)).add (right.mul (entry l j))
    have denominator := ((entry i i).mul (entry j j)).sub ((entry i j).pow 2)
    exact (entry k l).sub (numerator.div denominator hne)
  have ht := tendsto_ratio (conditional_positive hp hi hj hij)
    (fun k => conditional_positive (hb k) hi hj hij) (hc.tendsto.comp h)
  have he : Continuous (fun M : ArrayOn ι => pairDet M i j) := by unfold pairDet; fun_prop
  simp only [factor,ite_eq_right hij]
  exact ht.div ((he.tendsto A).comp h).sqrt (sqrt_pos.mpr hd).ne'

end PachSelection.Orthant
