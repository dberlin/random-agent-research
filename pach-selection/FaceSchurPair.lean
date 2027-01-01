module

public import FaceSchurFrame

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Orthant Orthant.SchurFrame Real Matrix Finset
variable {n m : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "κ" => Fin (n+1)
local notation "E" => Fin (n+1) → ℝ

def projection (I : Finset ι) : (κ → ℝ) →ₗ[ℝ] (κ → ℝ) :=
  LinearMap.id-((T.design I)ᵀ.toLin'.comp ((block I T.weights.covariance)⁻¹.toLin'.comp (T.design I).toLin'))

lemma projected_relation {I : Finset ι} (hc : I.card < n+2) (e : Fin (m+2) ≃ ↥(Iᶜ : Finset ι)) :
    ∑ j, T.weight (e j) • T.projected I (T.u (e j)) = 0 := by
  have hh : ∑ i, T.weight i • T.projected I (T.u i) = 0 := by
    have ht := congrArg (T.projection I) T.equilibrium
    rw [map_sum,map_zero] at ht
    simp only [map_smul] at ht
    exact ht
  have hz : ∑ i ∈ I, T.weight i • T.projected I (T.u i) = 0 := by
    refine sum_eq_zero fun i hi => ?_
    rw [projected,T.fitted_self hc i hi,sub_self,smul_zero]
  rw [← sum_add_sum_compl I,hz,zero_add,← sum_coe_sort (s := Iᶜ),← e.sum_comp] at hh
  exact hh

lemma off_design {I : Finset ι} {i j : ι} (hi : i ∉ I) (hj : j ∉ I) :
    T.design I *ᵥ (T.v i-T.v j) = 0 := by
  funext k
  change T.u k ⬝ᵥ (T.v i-T.v j) = 0
  rw [dotProduct_sub,T.on_facet k.val i (fun h => hi (h ▸ k.property)),
    T.on_facet k.val j (fun h => hj (h ▸ k.property)),sub_self]

lemma projected_pair {I : Finset ι} (i : ι) {k j : ι} (hk : k ∉ I) (hj : j ∉ I) :
    T.projected I (T.u i) ⬝ᵥ (T.v k-T.v j) = T.u i ⬝ᵥ (T.v k-T.v j) := by
  rw [projected,sub_dotProduct,T.fitted_dot,T.off_design hk hj,zero_dotProduct,sub_zero]

lemma projected_pos {I : Finset ι} (hc : I.card ≤ n) {i : ι} (hi : i ∉ I) :
    0 < T.projected I (T.u i) ⬝ᵥ T.projected I (T.u i) := by
  have hh : (Iᶜ : Finset ι).Nontrivial := by
    rw [← one_lt_card_iff_nontrivial,card_compl,Fintype.card_fin]; omega
  obtain ⟨j,hj,hji⟩ := hh.exists_ne i
  refine lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (fun hz => ?_)
  have he := T.projected_pair i (mem_compl.mp hj) hi
  rw [dotProduct_self_eq_zero.mp hz.symm,zero_dotProduct,T.normal_edge j i i hji.symm,ite_eq_left rfl] at he
  exact (T.height_pos i).ne he

lemma residual_frame {I : Finset ι} (hc : I.card < n+2) (e : Fin (m+2) ≃ ↥(Iᶜ : Finset ι)) :
    ∃ B : Matrix (Fin (m+1)) κ ℝ, ∀ i, Bᵀ *ᵥ (B *ᵥ T.projected I (T.u (e i))) = T.projected I (T.u (e i)) := by
  let r := fun i => T.projected I (T.u (e i))
  let R : Matrix (Fin (m+1)) κ ℝ := Matrix.of fun i => r i.succ
  let w := fun i : Fin (m+1) => T.v (e 0)-T.v (e i.succ)
  have h (i j : Fin (m+1)) : R i ⬝ᵥ w j = if i = j then T.height (e i.succ) else 0 := by
    change r i.succ ⬝ᵥ (T.v (e 0)-T.v (e j.succ)) = _
    have ne : (e i.succ).val ≠ (e 0).val := fun he => Fin.succ_ne_zero i (e.injective (Subtype.ext he))
    unfold r
    rw [T.projected_pair _ (mem_compl.mp (e 0).property) (mem_compl.mp (e j.succ).property),
      T.normal_edge _ _ _ ne]
    simp only [Subtype.val_inj,e.apply_eq_iff_eq,Fin.succ_inj]
  obtain ⟨B,hB⟩ := intrinsic_frame (dual_gram (R := R) (w := w)
    (fun i : Fin (m+1) => T.height_pos (e i.succ)) h)
  let L := Bᵀ.toLin'.comp B.toLin'-LinearMap.id
  have hs (i : Fin (m+1)) : L (r i.succ) = 0 := sub_eq_zero.mpr (hB i)
  have hz : ∑ i, T.weight (e i) • r i = 0 := T.projected_relation hc e
  have he := congrArg L hz
  rw [map_sum,map_zero,Fin.sum_univ_succ] at he
  simp only [map_smul,hs,smul_zero,sum_const_zero,add_zero] at he
  have h₀ : L (r 0) = 0 := (smul_eq_zero.mp he).resolve_left (T.weight_pos _).ne'
  refine ⟨B,fun i => ?_⟩
  refine sub_eq_zero.mp (show L (r i) = 0 from ?_)
  exact Fin.cases h₀ hs i

end PachSelection.FacetSimplex
