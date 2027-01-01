module

public import FaceLinearCentered
public import FaceLinearPayment

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real Clipped GramLift.Layer
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

lemma regular_displacement (hδ : fraction n q ≤ 0.000000000001) {R : Finset ι} (hr : R.card ≤ q) :
    squares F R ≤ 2*(∑ i ∈ R, ∑ j ∈ R, F.H i j^2)+0.000000000000001 := by
  have he (i j : ι) : F.signedEntry i j^2 ≤ 2*F.H i j^2+2*s n^2 := by
    by_cases h : i = j
    · simp only [signedEntry,ite_eq_left h,zero_pow (by decide : 2 ≠ 0)]; positivity
    rw [signedEntry,H,ite_eq_right h,ite_eq_right h]
    linarith only [sq_nonneg (F.x i j-2*s n)]
  have hh := sum_le_sum (s := R) fun i _ => sum_le_sum (s := R) fun j _ => he i j
  have hs : 0 ≤ s n := by unfold s; positivity
  have hp : (R.card:ℝ)*s n ≤ 0.000000000002 := by
    rw [fraction,div_le_iff₀ (by positivity)] at hδ
    rw [s,← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith only [hδ,show (R.card:ℝ) ≤ q by exact_mod_cast hr,show (0:ℝ) ≤ n by positivity]
  refine hh.trans ?_
  simp only [sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [pow_le_pow_left₀ (by positivity : 0 ≤ (R.card:ℝ)*s n) hp 2]

lemma nonempty_bonus {I : Finset ι} (h : (F.high I I).Nonempty)
    (hn : ∀ i j, 0 ≤ F.signedEntry i j) : 0.0000016 ≤ F.highMass I (F.high I I) := by
  obtain ⟨i,hi⟩ := h
  refine le_trans (by norm_num : (0.0000016:ℝ) ≤ 8*0.0000002) ?_
  exact (mem_filter.mp hi).2.trans (single_le_sum (f := GramLift.Layer.row F.signedEntry I)
    (fun j _ => sum_nonneg fun k _ => hn j k) hi)

theorem small_gain {I : Finset ι} {Z : ℝ} (hq : 4 ≤ q) (hi : I.card = q)
    (hδ : fraction n q ≤ 0.000000000001) (hX : F.LightMass q)
    (hn : ∀ i j, 0 ≤ F.signedEntry i j) (hb : (F.high I I).Nonempty)
    (hz : 0 < Z) (hs : Z/8 ≤ F.S I)
    (hh : (∑ i ∈ I \ F.high I I, ∑ j ∈ I \ F.high I I, F.H i j^2) < 0.14*Z) :
    F.penalty I < 2*F.S I+0.0000002*F.highMass I (F.high I I) := by
  let B := F.high I I
  have hB : B ⊆ I := filter_subset _ _
  have hr := F.regular_displacement hδ (R := I \ B) ((card_le_card sdiff_subset).trans_eq hi)
  have ht := F.strip_penalty (show I \ B ⊆ I from sdiff_subset)
  have he : I \ (I \ B) = B := by
    ext i; simp only [mem_sdiff]; exact ⟨fun h => by tauto,fun h => ⟨hB h,fun e => e.2 h⟩⟩
  rw [he] at ht
  have hc := F.charge_high (by omega : 2 ≤ q) hX hn I B
  unfold B at hr ht hc
  linarith only [hr,ht,hc,hh,hz,hs,F.nonempty_bonus hb hn]

end PachSelection.FacetWeights
