module

public import FaceExchangeLoss

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

/-- If `Y` is negative, the slope compensates both parts of the
`q Y⁻` loss. Otherwise use the sign-partition bound. -/
lemma extension_numbers {q m ε b P W Y L V : ℝ} (hq : 4 ≤ q) (hm : 0 ≤ m)
    (he : ε = q*m) (he' : ε ≤ 0.001) (hb : b = 1+5*ε) (hp : 0 < P)
    (hw : 0 ≤ W) (hw' : W ≤ ε) (hy : q*max 0 Y ≤ 5*P)
    (hl : L ≤ 2.1*m*(P+q*max 0 (-Y))) (hv : -(m*max 0 (-Y)) ≤ V) :
    (1-W)*(-28*m*P) ≤ -(b-1)*Y - L + 2*b*V := by
  have he₀ : 0 ≤ ε := hw.trans hw'
  have hb₀ : 0 ≤ b := by linarith
  have hb' : b ≤ 1.005 := by linarith
  have hw₁ : W ≤ 0.001 := hw'.trans he'
  have hmp := mul_le_mul_of_nonneg_right hw₁ (mul_nonneg hm hp.le)
  rcases le_total 0 Y with h | h
  · rw [max_eq_left (neg_nonpos.mpr h)] at hl hv
    rw [max_eq_right h] at hy
    have heY : (b-1)*Y ≤ 25*m*P := by
      rw [hb,he]; linarith only [mul_le_mul_of_nonneg_left hy hm]
    linarith only [hl,mul_le_mul_of_nonneg_left hv hb₀,hmp,heY,mul_nonneg hm hp.le]
  · rw [max_eq_right (neg_nonneg.mpr h)] at hl hv
    have hY : 4*(m*(-Y)) ≤ ε*(-Y) := by
      rw [he]; linarith only [mul_le_mul_of_nonneg_right hq (mul_nonneg hm (neg_nonneg.mpr h))]
    have hY' : b*m*(-Y) ≤ 1.005*(m*(-Y)) := by
      linarith only [mul_le_mul_of_nonneg_right hb' (mul_nonneg hm (neg_nonneg.mpr h))]
    rw [show b-1 = 5*ε by linarith]
    have hl' : L ≤ 2.1*m*P+2.1*ε*(-Y) := by rw [he]; linarith only [hl]
    linarith only [hl',mul_le_mul_of_nonneg_left hv hb₀,hmp,hY,hY',
      mul_nonneg hm hp.le,mul_nonneg he₀ (neg_nonneg.mpr h)]

/-- The remaining moment estimate is an absolute-edge bound at a
nonnegative fixed-cardinality maximum. -/
def EdgeBudget (q : ℕ) (b C P : ℝ) := ∀ I : Finset ι, I.card < q →
  let a := C-b*((I.card:ℝ)-1)
  0 ≤ F.score a I → (∀ J : Finset ι, J.card = I.card → F.score a J ≤ F.score a I) →
    (∑ i ∈ I, ∑ j ∈ I, |F.H i j|) ≤ 51*q*F.surplus q P I

theorem bounded_extension {m b C P : ℝ} (hw : ∀ i, F.w i ≤ m) (hq : 4 ≤ q)
    (he : (q:ℝ)*m ≤ 0.001) (hb : b = 1+5*(q*m)) (hc : 0.875*q ≤ C) (hc' : C ≤ 1.13*q)
    (hc₀ : C-b*((q:ℝ)-1) = q/8) (hp : F.envelope q b C P) (hP : 0 < P)
    (hA : F.EdgeBudget q b C P) {I : Finset ι} (hi : I.card < q)
    (hf : 0 ≤ F.score (C-b*((I.card:ℝ)-1)) I)
    (hmax : ∀ J : Finset ι, J.card = I.card →
      F.score (C-b*((I.card:ℝ)-1)) J ≤ F.score (C-b*((I.card:ℝ)-1)) I) :
    ∃ J : Finset ι, J.card = I.card+1 ∧ F.score (C-b*((I.card:ℝ)-1)) I - 28*m*P ≤
      F.score (C-b*((J.card:ℝ)-1)) J := by
  let a := C-b*((I.card:ℝ)-1)
  let Z := F.surplus q P I
  have hm := (F.pos 0).le.trans (hw 0)
  have hq' : 4 ≤ (q:ℝ) := by exact_mod_cast hq
  have hrq : (I.card:ℝ)+1 ≤ q := by exact_mod_cast (show I.card+1 ≤ q from hi)
  have hb' : 1 ≤ b := by rw [hb]; exact le_add_of_nonneg_right (by positivity)
  have hb₀ := zero_le_one.trans hb'
  have ha : 0 ≤ a-b := by unfold a; linarith only [hc₀,hq',mul_le_mul_of_nonneg_left hrq hb₀]
  have hZ : 0 ≤ Z := add_nonneg hP.le (mul_nonneg (Nat.cast_nonneg q) (le_max_left _ _))
  have hW : F.W I ≤ q*m := by
    have h := sum_le_sum (s := I) (fun i _ => hw i)
    rw [sum_const,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hm)
  have hY := F.envelope_Y hp hP.le hc hi.le hf
  have hY' : q*|F.Y I| ≤ 5*Z := by
    unfold Z surplus
    rcases le_total 0 (F.Y I) with h | h
    · rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]
      rw [max_eq_right h] at hY; linarith
    · rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h)]
      linarith only [hP,mul_nonneg (Nat.cast_nonneg q) (neg_nonneg.mpr h)]
  have hg : (∑ i ∈ I, F.removal a b I i) ≤ 2*Z := by
    rw [F.sum_removal,show a+b*((I.card:ℝ)-1) = C by unfold a; ring]
    have h := hp I hi.le
    change F.score a I ≤ P at h
    unfold Z surplus
    have hc₁ : 0 ≤ C := (by positivity : (0:ℝ) ≤ 0.875*q).trans hc
    linarith only [h,mul_le_mul_of_nonneg_right hc' (le_max_left 0 (-F.Y I)),
      mul_nonneg (Nat.cast_nonneg q) (le_max_left 0 (-F.Y I)),
      mul_le_mul_of_nonneg_left (le_max_right 0 (-F.Y I)) hc₁]
  have hN : 0 ≤ F.removals a b I := sum_nonneg fun _ _ => le_max_left _ _
  have hh := F.exchange_negative hmax hw hW hb' (show 0 ≤ a by linarith) hZ hg
  have hl := (removal_numbers (by exact_mod_cast hi.le : (I.card:ℝ) ≤ q)
    hq' hm rfl he hb hZ hN hY' (abs_nonneg _) (F.envelope_abs_y (by omega) hp hc hi.le)
    (show (q:ℝ)*max 0 (-F.Y I) ≤ Z from le_add_of_nonneg_left hP.le) (le_max_left _ _)
    (hA I hi hf hmax) (F.weighted_loss_bound I hw hg) hh).2
  have he' := extension_numbers hq' hm rfl he hb hP
    (show 0 ≤ F.W I from sum_nonneg fun i _ => (F.pos i).le) hW hY hl (F.V_lower I hw)
  have hw' : F.W I < 1 := by linarith
  obtain ⟨j,hj,hj',_⟩ := F.maximizing_step I (a-b) (b-1) hw'
  have hsum := sum_le_sum (s := Iᶜ) (fun k hk => mul_le_mul_of_nonneg_left
    (sub_le_sub (hj' k (mem_compl.mp hk)) (le_refl (F.score a I))) (F.pos k).le)
  rw [F.extension_gain,← sum_mul,cut I F.w,F.mass] at hsum
  have hJ : (insert j I).card = I.card+1 := card_insert_of_notMem hj
  refine ⟨insert j I,hJ,?_⟩
  rw [hJ,Nat.cast_add,Nat.cast_one,show C-b*((I.card:ℝ)+1-1) = a-b by unfold a; ring]
  change F.score a I - _ ≤ _
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hw')
  unfold W at *
  linarith only [hsum,he',mul_nonneg ha F.V_nonneg]

end PachSelection.FacetWeights
