module

public import FaceClippedRound

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open GramLift.Rounding Finset
variable {n q : ℕ} {F : FacetWeights n} (C : Clipped F q)
local notation "ι" => Fin (n+2)

def bits (J : Finset ι) (i : ι) : ℝ := if i ∈ J then 1 else 0

lemma total_on (z : ι → ℝ) : (∑ i, restrictTo C.light z i) = ∑ i ∈ C.light, z i := by
  rw [← sum_attach C.light z]; rfl

lemma binary_bits {J : Finset ι} (hj : J ⊆ C.light) (hc : J.card = C.count) : C.binary (bits J) := by
  refine ⟨⟨fun i => ?_,?_⟩,fun i _ => ?_⟩
  · unfold restrictTo bits; split <;> norm_num
  · rw [C.total_on,← sum_subset hj (fun i _ hi => by simp [bits,hi])]
    rw [sum_congr rfl (fun i hi => show bits J i = 1 from ite_eq_left hi),sum_const,nsmul_eq_mul,hc,mul_one]
  unfold bits; split <;> simp

lemma maximal (hqn : q ≤ n) : ∃ J ⊆ C.light, J.card = C.count ∧ ∀ z, C.binary z → C.score z ≤ C.score (bits J) := by
  have hq : C.count ≤ C.light.card := by
    rw [count,light,card_compl,Fintype.card_fin]; omega
  obtain ⟨I,hI,hc⟩ := exists_subset_card_eq hq
  obtain ⟨J,hJ,hmax⟩ := exists_max_image (C.light.powersetCard C.count) (fun J => C.score (bits J))
    ⟨I,mem_powersetCard.mpr ⟨hI,hc⟩⟩
  obtain ⟨hsub,hsize⟩ := mem_powersetCard.mp hJ
  refine ⟨J,hsub,hsize,fun z hz => ?_⟩
  let K := C.light.filter (fun i => z i = 1)
  have hk (i : ι) (hi : i ∈ C.light) : bits K i = z i := by
    rcases hz.2 i hi with he|he <;> simp [bits,K,hi,he]
  have hh : K.card = C.count := by
    have ht := hz.1.2
    rw [C.total_on,sum_congr rfl (fun i hi => (hk i hi).symm),
      ← sum_subset (filter_subset (fun i => z i = 1) C.light) (fun i _ he => by
        exact show bits K i = 0 from ite_eq_right he)] at ht
    change (∑ i ∈ K, bits K i) = _ at ht
    rw [sum_congr rfl (fun i hi => show bits K i = 1 from ite_eq_left hi),sum_const,nsmul_eq_mul,mul_one] at ht
    exact_mod_cast ht
  have hb := hmax K (mem_powersetCard.mpr ⟨filter_subset _ _,hh⟩)
  have he : restrictTo C.light (bits K) = restrictTo C.light z := funext fun i => hk _ i.property
  obtain ⟨L,c,h⟩ := C.score_form
  rw [h,h,he] at hb
  rw [h,h]
  exact hb

lemma midpoint (hqn : q ≤ n) {z : ι → ℝ} (hz : C.feasible z) :
    C.feasible (fun i => (z i+C.a i)/2) := by
  have hi := C.initial hqn
  constructor
  · intro i
    have hh : z i.val ∈ Set.Icc (0:ℝ) 1 := hz.1 i
    have hk : C.a i.val ∈ Set.Icc (0:ℝ) 1 := hi.1 i
    change (z i.val+C.a i.val)/2 ∈ Set.Icc (0:ℝ) 1
    constructor <;> linarith only [hh.1,hh.2,hk.1,hk.2]
  rw [C.total_on,← Finset.sum_div,sum_add_distrib,← C.total_on,← C.total_on,hz.2,hi.2]
  ring

theorem max_variation (hq : 2 ≤ q) (hqn : q ≤ n) {b : ℝ} (hb : 0 ≤ b)
    (hX : ∀ I : Finset ι, I.card ≤ q → (∀ i ∈ I, ∀ j ∈ I, 0 ≤ F.signedEntry i j) →
      GramLift.Rounding.mass F.signedEntry I ≤ b*I.card) {z : ι → ℝ} (hz : C.binary z)
    (hm : ∀ y, C.binary y → C.score y ≤ C.score z) : -16*b ≤ C.variation z := by
  have he := C.score_round hq hb hX hm (C.midpoint hqn hz.1)
  rw [C.half_score] at he
  unfold score at he
  linarith only [he]

end PachSelection.FacetWeights.Clipped
