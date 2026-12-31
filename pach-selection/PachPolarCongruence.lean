module

public import PachPolarGrowth
import all PachPolar

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real Module
open scoped RealInnerProductSpace
variable {m : ℕ} {z z' : V (m+1)} {e : Frame z} {f : Frame z'}
  {L M : Change m} {C D : Cone m}
local notation "ι" => Fin (m+1)

lemma Chart.determined (h : Chart C e L) : C = generated e L := by
  obtain ⟨hp,hd⟩ := generated_sections h.unit e L
  have h' := (paired_charts h.unit hp hd).1
  have hle {A B : Cone m} (ha : Chart A e L) (hb : Chart B e L) : A ≤ B := by
    intro u hu
    rcases (ha.nonneg u hu).eq_or_lt with ht|ht
    · rw [zero_height ha.section_eq hu ht.symm]; exact B.zero_mem
    have hs : ⟪z,u⟫⁻¹ • u ∈ unitSection z B := by
      rw [hb.section_eq,← ha.section_eq]
      exact ⟨A.smul_mem (inv_pos.mpr ht).le hu,by rw [real_inner_smul_right,inv_mul_cancel₀ ht.ne']⟩
    have he := B.smul_mem ht.le hs.1
    rwa [smul_inv_smul₀ ht.ne'] at he
  exact le_antisymm (hle h h') (hle h' h)

lemma tips_gram (hz : ‖z‖ = 1) (e : Frame z) (L M : Change m) (i j : ι) :
    ⟪tips e L i,tips e M j⟫ = 1+⟪shape L i,shape M j⟫ := by
  rw [tips,tips,inner_add_left,inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,hz,
    one_pow,embed_orth,real_inner_comm z,embed_orth,embed_inner,add_zero,zero_add]

lemma tips_independent (hz : ‖z‖ = 1) (e : Frame z) (L : Change m) : LinearIndependent ℝ (tips e L) := by
  have h (i j : ι) : ⟪tips e (opposite L) i,tips e L j⟫ = if j = i then (m:ℝ)+1 else 0 := by
    rw [tips_gram hz,shape,shape,opposite_pair,w_gram]
    by_cases hij : i = j
    · subst j; rw [ite_eq_left rfl,ite_eq_left rfl]; field_simp; ring
    · rw [ite_eq_right hij,ite_eq_right (Ne.symm hij)]; field_simp; ring
  apply Fintype.linearIndependent_iff.mpr
  intro a ha i
  have ht := congrArg (fun u => ⟪tips e (opposite L) i,u⟫) ha
  simp only [inner_zero_right,inner_sum,real_inner_smul_right,h,mul_ite,mul_zero,sum_ite_eq',
    mem_univ,ite_true] at ht
  exact (mul_eq_zero.mp ht).resolve_right (by positivity)

/-- Full ordered bases with the same Gram matrix are related by a genuine
ambient orthogonal transformation. -/
lemma equal_gram {u v : ι → V (m+1)} (hu : LinearIndependent ℝ u) (hv : LinearIndependent ℝ v)
    (he : ∀ i j, ⟪u i,u j⟫ = ⟪v i,v j⟫) :
    ∃ U : V (m+1) ≃ₗᵢ[ℝ] V (m+1), ∀ i, U (u i) = v i := by
  let A := basisOfLinearIndependentOfCardEqFinrank hu (by simp)
  let B := basisOfLinearIndependentOfCardEqFinrank hv (by simp)
  let F := A.equiv B (Equiv.refl ι)
  have hf (i : ι) : F (A i) = B i := by simp [F]
  have h (i j : ι) : ⟪B i,B j⟫ = ⟪A i,A j⟫ := by simpa [A,B] using (he i j).symm
  have hn (x : V (m+1)) : ‖F x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,← A.sum_repr x]
    simp only [map_sum,map_smul,hf,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,h]
  refine ⟨⟨F,hn⟩,fun i => ?_⟩
  change F (u i) = v i
  simpa only [A,B,coe_basisOfLinearIndependentOfCardEqFinrank] using hf i

def Congruent (C D : Cone m) := ∃ U : V (m+1) ≃ₗᵢ[ℝ] V (m+1),
  U '' (C : Set (V (m+1))) = (D : Set (V (m+1)))

lemma hull_transport {u v : ι → V (m+1)} (U : V (m+1) ≃ₗᵢ[ℝ] V (m+1))
    (h : ∀ i, U (u i) = v i) :
    Congruent (PointedCone.hull ℝ (Set.range u)) (PointedCone.hull ℝ (Set.range v)) := by
  have hsub {a b : ι → V (m+1)} (F : V (m+1) ≃ₗᵢ[ℝ] V (m+1)) (he : ∀ i, F (a i) = b i)
      {x : V (m+1)} (hx : x ∈ PointedCone.hull ℝ (Set.range a)) :
      F x ∈ PointedCone.hull ℝ (Set.range b) := by
    obtain ⟨s,hs,h₀,rfl⟩ := PointedCone.mem_hull_set.mp hx
    change F (∑ y ∈ s.support, s y • y) ∈ _
    rw [map_sum]
    apply Submodule.sum_mem
    intro y hy
    rw [map_smul]
    apply PointedCone.smul_mem _ (h₀ y)
    obtain ⟨i,rfl⟩ := hs hy
    rw [he]
    exact PointedCone.subset_hull (Set.mem_range_self i)
  refine ⟨U,Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨x,hx,rfl⟩; exact hsub U h hx
  · intro y hy
    exact ⟨U.symm y,hsub U.symm (fun i => by rw [← h i,U.symm_apply_apply]) hy,U.apply_symm_apply y⟩

lemma chart_congruent (h : Chart C e L) (h' : Chart D f M)
    (he : ∀ i j, ⟪shape L i,shape L j⟫ = ⟪shape M i,shape M j⟫) : Congruent C D := by
  obtain ⟨U,hU⟩ := equal_gram (tips_independent h.unit e L) (tips_independent h'.unit f M)
    (fun i j => by rw [tips_gram h.unit,tips_gram h'.unit,he])
  rw [h.determined,h'.determined]
  exact hull_transport U hU

end PachSelection.PolarComparison
