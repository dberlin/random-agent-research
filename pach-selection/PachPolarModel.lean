module

public import ApexSectionInterval
public import PachPolar

@[expose] public section
noncomputable section
namespace PachSelection.PolarComparison
open ApexSection Finset Real MeasureTheory
open scoped RealInnerProductSpace
variable {m : ℕ}
local notation "ι" => Fin (m+1)

/-- Orthogonal projection of the coordinate vertices to the sum-zero
hyperplane, expressed in orthonormal transverse coordinates. -/
def flat (m : ℕ) := frame (axis_norm m)

def w (i : ι) := trans (flat m) (axis_norm m) (WithLp.toLp 2 (ApexSection.unit i))

lemma w_coordinate (i j : ι) : embed (flat m) (w i) j = (if j = i then 1 else 0) - 1/((m:ℝ)+1) := by
  rw [w,embed_trans,axis_inner]
  change (if j = i then 1 else 0) - (∑ k, ApexSection.unit i k)/ApexProfile.heightNorm m *
    (1/ApexProfile.heightNorm m) = _
  rw [unit_sum,div_mul_div_comm,one_mul,← sq]
  unfold ApexProfile.heightNorm
  rw [sq_sqrt (by positivity)]

lemma coordinate_sum (x : V m) : ∑ i, embed (flat m) x i = 0 := by
  have h := embed_orth (flat m) x
  rw [axis_inner] at h
  exact (div_eq_zero_iff.mp h).resolve_right (by unfold ApexProfile.heightNorm; positivity)

lemma w_inner (i : ι) (x : V m) : ⟪w i,x⟫ = embed (flat m) x i := by
  have h : ⟪w i,x⟫ = ⟪embed (flat m) (w i),embed (flat m) x⟫ :=
    ((flat m).inner_map_map (w i) x).symm
  rw [h,EuclideanSpace.inner_eq_star_dotProduct,star_trivial]
  change (∑ j, embed (flat m) x j * embed (flat m) (w i) j) = _
  simp only [w_coordinate,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,
    ite_true,← sum_mul,coordinate_sum,zero_mul,sub_zero]

lemma w_gram (i j : ι) : ⟪w i,w j⟫ = (if i = j then 1 else 0)-1/((m:ℝ)+1) := by
  rw [w_inner,w_coordinate]

lemma w_norm (i : ι) : ‖w i‖^2 = 1-1/((m:ℝ)+1) := by
  rw [← real_inner_self_eq_norm_sq,w_gram,ite_eq_left rfl]

lemma w_sum (m : ℕ) : ∑ i : Fin (m+1), w i = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [w_inner,coordinate_sum]

/-- The tight frame reconstruction avoids choosing a basis by deleting
a particular vertex. -/
lemma w_expansion (x : V m) : ∑ i : ι, ⟪w i,x⟫ • w i = x := by
  apply embed_injective (flat m)
  rw [embed_sum]
  ext j
  simp only [WithLp.ofLp_sum,Finset.sum_apply,embed_smul,PiLp.smul_apply,smul_eq_mul,w_coordinate,
    w_inner,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,
    ← sum_mul,coordinate_sum,zero_mul,sub_zero]

lemma w_regular (m : ℕ) : Regular (fun i : Fin (m+1) => w i) := by
  refine ⟨w_sum _,2,by norm_num,?_⟩
  intro i j hij
  rw [dist_eq_norm,norm_sub_sq_real,w_norm,w_norm,w_gram,ite_eq_right hij]
  ring

lemma simplex_hull (v : ι → V m) : simplex v = convexHull ℝ (Set.range v) := by
  ext x
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact mem_convexHull_of_exists_fintype c v hc.1 hc.2 (fun i => Set.mem_range_self i) rfl
  · intro hx
    rw [convexHull_range_eq_exists_affineCombination] at hx
    obtain ⟨s,p,hp,hs,he⟩ := hx
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hs] at he
    refine ⟨fun i => if i ∈ s then p i else 0,⟨fun i => ?_,?_⟩,?_⟩
    · dsimp only
      split
      · next h => exact hp i h
      · exact le_rfl
    · simpa only [← sum_filter,filter_mem_eq_inter,univ_inter] using hs
    · simp only [ite_smul,zero_smul,← sum_filter,filter_mem_eq_inter,univ_inter,he]

lemma w_membership (x : V m) : x ∈ simplex (fun i : ι => w i) ↔
    ∀ i : ι, -1/((m:ℝ)+1) ≤ ⟪w i,x⟫ := by
  constructor
  · rintro ⟨c,hc,rfl⟩ i
    rw [inner_sum]
    simp only [real_inner_smul_right,w_gram,mul_sub,mul_ite,mul_one,mul_zero,sum_sub_distrib,
      sum_ite_eq,mem_univ,ite_true,← sum_mul,hc.2,one_mul]
    rw [neg_div]
    linarith only [hc.1 i]
  · intro h
    simp only [neg_div] at h
    refine ⟨fun i => ⟪w i,x⟫+1/((m:ℝ)+1),⟨fun i => by dsimp; linarith only [h i],?_⟩,?_⟩
    · simp only [sum_add_distrib,w_inner,coordinate_sum,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,Nat.cast_succ,zero_add]
      field_simp
    · simp only [add_smul,sum_add_distrib,w_expansion,← smul_sum,w_sum,smul_zero,add_zero]

end PachSelection.PolarComparison
