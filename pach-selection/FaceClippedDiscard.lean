module

public import FaceClippedSubblock

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open GramLift.Rounding Finset
variable {n q : ℕ} {F : FacetWeights n} {C : Clipped F q}
local notation "ι" => Fin (n+2)

def kept (C : Clipped F q) (J : Finset ι) := J.filter (fun i => C.a i ≤ 1/2)

lemma omitted_light {J : Finset ι} (hj : J ⊆ C.light) (hd : fraction n q ≤ 0.0004) :
    ((J \ C.kept J).card:ℝ) ≤ 5*C.spread := by
  have hh (i : ι) (hi : i ∈ J \ C.kept J) : 0.2 ≤ (C.a i-fraction n q)^2 := by
    have ht : 1/2 < C.a i := lt_of_not_ge (fun he => (mem_sdiff.mp hi).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hi).1,he⟩))
    have he : 0.499 ≤ C.a i-fraction n q := by linarith only [ht,hd]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.499) he 2]
  have hu : (∑ _i ∈ J \ C.kept J, (0.2:ℝ)) ≤ C.spread := (sum_le_sum hh).trans
    (sum_le_sum_of_subset_of_nonneg (fun _ hi => hj (mem_sdiff.mp hi).1) (fun _ _ _ => sq_nonneg _))
  rw [sum_const,nsmul_eq_mul] at hu
  linarith only [hu]

lemma discarded_cost {I R : Finset ι} (hr : R ⊆ I) (h : Restricted q 0.0001 F.signedEntry)
    (hi : I.card ≤ q) : squares F I ≤ squares F R+2*0.0001^2*(I \ R).card := by
  have hs := restricted_block h hi
  have he (i : ι) (hi' : i ∈ I) : (∑ j ∈ I, F.signedEntry i j^2) ≤ 0.0001^2 := by
    rw [← sum_coe_sort (s := I)]
    exact hs.row (fun j k => F.signed_symm j.val k.val) (by norm_num) ⟨i,hi'⟩
  have hp : (∑ i ∈ I \ R, ∑ j ∈ I, F.signedEntry i j^2) ≤ ((I \ R).card:ℝ)*0.0001^2 := by
    have hh := sum_le_sum (s := I \ R) fun i hi' => he i (mem_sdiff.mp hi').1
    rwa [sum_const,nsmul_eq_mul] at hh
  have hh : (∑ i ∈ R, ∑ j ∈ I \ R, F.signedEntry i j^2) ≤ ((I \ R).card:ℝ)*0.0001^2 := by
    rw [sum_comm]
    refine le_trans (sum_le_sum fun j _ => ?_) hp
    rw [sum_congr rfl (fun i (_ : i ∈ R) => congrArg (fun x : ℝ => x^2) (F.signed_symm i j))]
    exact sum_le_sum_of_subset_of_nonneg hr (fun _ _ _ => sq_nonneg _)
  have ht : (∑ i ∈ R, ∑ j ∈ I, F.signedEntry i j^2) =
      (∑ i ∈ R, ∑ j ∈ I \ R, F.signedEntry i j^2)+squares F R := by
    unfold squares
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (sum_sdiff hr).symm
  rw [squares,← sum_sdiff hr,ht]
  linarith only [hp,hh]

lemma block_count {J : Finset ι} (hj : J ⊆ C.light) (hc : J.card = C.count) (hqn : q ≤ n) :
    (C.heavy ∪ J).card = q := by
  have hdis : Disjoint C.heavy J := disjoint_left.mpr fun i hi hj' => (mem_compl.mp (hj hj')) hi
  rw [card_union_of_disjoint hdis,hc,count,Nat.add_sub_of_le (C.heavy_lt hqn).le]

theorem selected_squares {J : Finset ι} (hj : J ⊆ C.light) (hc : J.card = C.count)
    (hm : ∀ z, C.binary z → C.score z ≤ C.score (bits J)) (hd : fraction n q ≤ 0.0004)
    (hq : 4 ≤ q) (hqn : q ≤ n) (hX : SmallPositive F q) (hx : Restricted q 0.0001 F.signedEntry) :
    squares F (C.heavy ∪ J) ≤ 0.008*max (C.variation (bits J)) 0+0.000000065+0.0000001*C.cost := by
  have hr : C.kept J ⊆ J := filter_subset _ _
  have ht := small_block_squares hr (fun _ hi => (mem_filter.mp hi).2) hj hc hm hq hqn hX hx
  have hs := discarded_cost (hr.trans (show J ⊆ C.heavy ∪ J from subset_union_right)) hx
    (block_count hj hc hqn).le
  have hh : (C.heavy ∪ J) \ C.kept J ⊆ C.heavy ∪ (J \ C.kept J) := by
    intro i hi
    obtain ⟨hu,hn⟩ := mem_sdiff.mp hi
    exact mem_union.mpr ((mem_union.mp hu).imp_right (fun h => mem_sdiff.mpr ⟨h,hn⟩))
  have hc' : (((C.heavy ∪ J) \ C.kept J).card:ℝ) ≤ C.heavy.card+((J \ C.kept J).card:ℝ) := by
    exact_mod_cast (card_le_card hh).trans (card_union_le _ _)
  rw [cost]
  linarith only [ht,hs,hc',omitted_light hj hd,show 0 ≤ (C.heavy.card:ℝ) by positivity]

end PachSelection.FacetWeights.Clipped
