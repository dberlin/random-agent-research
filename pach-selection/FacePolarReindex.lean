module

public import FacePolarProbability
public import FaceTrialAngle

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Matrix Real Finset GramLift Orthant WithLp
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)

lemma trial_relabel {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (A : Matrix κ κ ℝ) (t : κ → ℝ) :
    trial (A.submatrix e.symm e.symm) (t ∘ e.symm) = trial A t := by
  have h (i : ι) : ((A.submatrix e.symm e.symm) *ᵥ (t ∘ e.symm)) i = (A *ᵥ t) (e.symm i) :=
    e.symm.sum_comp (fun j => A (e.symm i) j * t j)
  have he : (t ∘ e.symm) ⬝ᵥ (A.submatrix e.symm e.symm) *ᵥ (t ∘ e.symm) = t ⬝ᵥ A *ᵥ t := by
    change (∑ i, (t ∘ e.symm) i * ((A.submatrix e.symm e.symm) *ᵥ (t ∘ e.symm)) i) = _
    simp only [h]
    exact e.symm.sum_comp (fun i => t i * (A *ᵥ t) i)
  have hp : (∏ i, ((t ∘ e.symm) i)^2) = ∏ i, t i^2 := e.symm.prod_comp (fun i => t i^2)
  rw [trial,trial,det_submatrix_equiv_self,Fintype.card_congr e.symm,hp,he]

lemma normal_independent {v : ι → V (m+1)} (hp : (normalGram v).PosDef) : LinearIndependent ℝ v := by
  apply Fintype.linearIndependent_iff.mpr
  intro t ht i
  have h : t = 0 := by
    by_contra hn
    have hh := hp.dotProduct_mulVec_pos hn
    rw [star_trivial,gram_energy,ht,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hh
    exact lt_irrefl _ hh
  rw [h]; rfl

variable {κ : Type} [DecidableEq κ] {I : Finset κ} {A : ArrayOn κ}

lemma block_normals (ha : Positive I A) (e : ↥I ≃ ι) :
    ∃ v : ι → V (m+1), normalGram v = (block I A).submatrix e.symm e.symm := by
  obtain ⟨B,_,he⟩ := block_factor ha
  let v := fun i => toLp 2 (fun j => B (e.symm i) (e.symm j))
  refine ⟨v,?_⟩
  ext i j
  rw [normalGram,Matrix.of_apply,real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,star_trivial,
    ← he,Matrix.submatrix_apply,Matrix.mul_apply]
  exact e.symm.sum_comp (fun k => B (e.symm i) k * B (e.symm j) k)

lemma regular_section_angle (ha : Positive I A) (e : ↥I ≃ ι)
    {s r : ℝ} (hr : 0 < r) (h : r = 1+s-(Fintype.card ι:ℝ)*s)
    {b : ℝ} (hb : 0 < b) (hb' : b^2 = (Fintype.card ι:ℝ)*(1+s)/r)
    (hreg : (block I A).submatrix e.symm e.symm = referenceGram ι s) :
    probability I A = angle (dual (canonical m b hb)) := by
  let c := √(r/(Fintype.card ι:ℝ))
  have hc : 0 < c := by unfold c; positivity
  have hc' : c^2 = r/(Fintype.card ι:ℝ) := Real.sq_sqrt (by positivity)
  let v := tips (flat m) (scale m b hb)
  let u := fun i => c • v i
  have hv : LinearIndependent ℝ v := tips_independent (axis_norm m) _ _
  have hu (i) : u i ≠ 0 := smul_ne_zero hc.ne' (hv.ne_zero i)
  have hh : PointedCone.hull ℝ (Set.range u) = canonical m b hb := by
    change PointedCone.hull ℝ (Set.range u) = PointedCone.hull ℝ (Set.range v)
    apply le_antisymm <;> apply Submodule.span_le.mpr
    · rintro _ ⟨i,rfl⟩
      exact PointedCone.smul_mem _ hc.le (PointedCone.subset_hull (Set.mem_range_self i))
    · rintro _ ⟨i,rfl⟩
      have h' := (PointedCone.hull ℝ (Set.range u)).smul_mem (inv_nonneg.mpr hc.le)
        (PointedCone.subset_hull (Set.mem_range_self i))
      change c⁻¹ • (c • v i) ∈ _ at h'
      rwa [inv_smul_smul₀ hc.ne'] at h'
  rw [← hh]
  refine projection_angle ha e u hu ?_
  intro i j
  have ht : ⟪v (e i),v (e j)⟫ = sectionGram (scale m b hb) (e i) (e j) :=
    tips_gram (axis_norm m) _ _ _ _ _
  have hA : referenceGram ι s (e i) (e j) = A i.val j.val := by
    rw [← hreg,Matrix.submatrix_apply,e.symm_apply_apply,e.symm_apply_apply]; rfl
  rw [normalGram,Matrix.of_apply,show u (e i) = c • v (e i) from rfl,
    show u (e j) = c • v (e j) from rfl,real_inner_smul_left,real_inner_smul_right,ht,
    scale_gram hr h hb hb',Matrix.smul_apply,smul_eq_mul,hA,← mul_assoc,← sq,hc']
  have hq : (0:ℝ) < Fintype.card ι := by positivity
  field_simp

theorem trial_probability (hm : 0 < m) (ha : Positive I A) {B : ArrayOn κ} (hb : Positive I B)
    (e : ↥I ≃ ι) {s : ℝ} (hs : 0 ≤ s) (hr : 0 < 1+s-(Fintype.card ι:ℝ)*s)
    (hreg : (block I B).submatrix e.symm e.symm = referenceGram ι s)
    {t : ↥I → ℝ} (ht : ∀ i, 0 < t i) (htrial : trial (block I B) 1 < trial (block I A) t) :
    probability I A < probability I B := by
  obtain ⟨v,hv⟩ := block_normals ha e
  have hp : (normalGram v).PosDef := hv.symm ▸ (block_posDef ha).submatrix e.symm.injective
  have hi := normal_independent hp
  let r := 1+s-(Fintype.card ι:ℝ)*s
  let b := √((Fintype.card ι:ℝ)*(1+s)/r)
  have hb₀ : 0 < b := by unfold b r; positivity
  have hb₁ : b^2 = (Fintype.card ι:ℝ)*(1+s)/r := Real.sq_sqrt (by unfold r; positivity)
  have h₀ (i j) : normalGram v (e i) (e j) = A i.val j.val := by
    rw [hv,Matrix.submatrix_apply,e.symm_apply_apply,e.symm_apply_apply]; rfl
  rw [projection_angle ha e v hi.ne_zero h₀,regular_section_angle hb e hr rfl hb₀ hb₁ hreg]
  refine trial_strict_angle hm v hi hp hr rfl hb₀ hb₁ (u := t ∘ e.symm) (fun i => ht _) ?_
  rw [hv,trial_relabel,← hreg]
  exact (trial_relabel e (block I B) 1).trans_lt htrial

end PachSelection.PolarComparison
