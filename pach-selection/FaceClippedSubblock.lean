module

public import FaceProjectedPayment
public import FaceClippedPerturb

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights.Clipped
open GramLift.Rounding Finset Real
variable {n q : ℕ} {F : FacetWeights n} {C : Clipped F q}
local notation "ι" => Fin (n+2)

def SmallPositive (F : FacetWeights n) (q : ℕ) :=
  ∀ I : Finset ι, I.card ≤ q → (∀ i ∈ I, ∀ j ∈ I, 0 ≤ F.signedEntry i j) →
    GramLift.Rounding.mass F.signedEntry I ≤ 0.00000001*I.card

def squares (F : FacetWeights n) (I : Finset ι) := ∑ i ∈ I, ∑ j ∈ I, F.signedEntry i j^2

lemma restricted_block {I : Finset ι} {σ : ℝ} (h : Restricted q σ F.signedEntry) (hi : I.card ≤ q) :
    spectral (blockOf F.signedEntry I) σ := by
  intro v
  have ht := h I hi (liftTo I v)
  have hsum (f : ι → ℝ) : (∑ i ∈ I, f i) = ∑ i : ↥I, f i.val := (sum_attach I f).symm
  have he (i : ↥I) : liftTo I v i.val = v i := lift_in I v _ i.property
  simp only [hsum,he] at ht
  exact ht

lemma squares_eq (F : FacetWeights n) (I : Finset ι) :
    squares F I = ∑ i : ↥I, ∑ j : ↥I, blockOf F.signedEntry I i j^2 := by
  rw [squares,← sum_coe_sort (s := I)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_coe_sort (s := I)]
  rfl

lemma selected_sign {J R : Finset ι} (hr : R ⊆ J) (ha : ∀ i ∈ R, C.a i ≤ 1/2)
    (hj : J ⊆ C.light) (hc : J.card = C.count)
    (hm : ∀ z, C.binary z → C.score z ≤ C.score (bits J))
    (hq : 4 ≤ q) (hqn : q ≤ n) (hX : SmallPositive F q)
    (hne : R.Nonempty) (v : ↥R → ℝ) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    bilinear (blockOf F.signedEntry R) (GramLift.Rounding.center v) (GramLift.Rounding.center v) ≤ 48*C.variation (bits J)+768*0.00000001 := by
  have : Nonempty ↥R := by obtain ⟨i,hi⟩ := hne; exact ⟨⟨i,hi⟩⟩
  rw [← lift_form]
  refine perturb_bound (v := liftTo R (GramLift.Rounding.center v)) (b := 0.00000001) (by omega : 2 ≤ q)
    hqn (by norm_num) hX (C.binary_bits hj hc) hm ?_
    ((lift_sum R (GramLift.Rounding.center v)).trans (center_sum v)) ?_
  · intro i hi
    have h : i ∈ R := by_contra fun he => hi (lift_out R _ _ he)
    exact ⟨hj (hr h),ite_eq_left (hr h),ha i h⟩
  intro i
  by_cases h : i ∈ R
  · rw [lift_in _ _ _ h]; exact center_bound hv _
  rw [lift_out _ _ _ h]; norm_num

theorem small_block_squares {J R : Finset ι} (hr : R ⊆ J) (ha : ∀ i ∈ R, C.a i ≤ 1/2)
    (hj : J ⊆ C.light) (hc : J.card = C.count)
    (hm : ∀ z, C.binary z → C.score z ≤ C.score (bits J))
    (hq : 4 ≤ q) (hqn : q ≤ n) (hX : SmallPositive F q) (hx : Restricted q 0.0001 F.signedEntry) :
    squares F R ≤ 0.008*max (C.variation (bits J)) 0+0.000000065 := by
  rcases eq_empty_or_nonempty R with h|h
  · rw [h,squares,sum_empty]; positivity
  have : Nonempty ↥R := by obtain ⟨i,hi⟩ := h; exact ⟨⟨i,hi⟩⟩
  have hle : R.card ≤ q := (card_le_card hr).trans (hc.trans_le (Nat.sub_le _ _))
  have ht := projected_payment (restricted_block hx hle) (fun i j => F.signed_symm i.val j.val)
    (fun i => by simp [blockOf,signedEntry]) (by norm_num)
    (selected_sign hr ha hj hc hm hq hqn hX h)
  rw [← squares_eq] at ht
  let V := C.variation (bits J)
  have hv : 0 ≤ max V 0 := le_max_right _ _
  have hu : 0.0001*π*(48*V+768*0.00000001+4*0.0001) ≤
      0.0001*3.1416*(48*max V 0+768*0.00000001+4*0.0001) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ 0.0001*π by positivity))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left pi_lt_d4.le (by norm_num)) (by positivity))
    linarith only [le_max_left V 0]
  change squares F R ≤ 0.008*max V 0+0.000000065
  linarith only [ht,hu,hv]

end PachSelection.FacetWeights.Clipped
