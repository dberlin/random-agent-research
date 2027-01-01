module

public import FaceSignSurplus

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset
variable {n q : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def removals (a b : ℝ) (I : Finset ι) := ∑ i ∈ I, max 0 (-F.removal a b I i)

lemma center_le_max {m : ℝ} (hw : ∀ i, F.w i ≤ m) : center n ≤ m := by
  have h : (∑ i, F.w i) ≤ ∑ _i : ι, m := sum_le_sum fun i _ => hw i
  rw [F.mass,sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at h
  rw [center,div_le_iff₀ (by positivity),mul_comm]; exact h

lemma V_lower (I : Finset ι) {m : ℝ} (hw : ∀ i, F.w i ≤ m) :
    -(m*max 0 (-F.Y I)) ≤ F.V I := by
  have h : 0 ≤ center n := by unfold center; positivity
  linarith only [(F.V_range I).1,mul_le_mul_of_nonneg_right (F.center_le_max hw)
    (le_max_left 0 (-F.Y I)),mul_le_mul_of_nonneg_left (le_max_right 0 (-F.Y I)) h]

lemma weighted_loss_bound (I : Finset ι) {m a b Z : ℝ} (hw : ∀ i, F.w i ≤ m)
    (hg : (∑ i ∈ I, F.removal a b I i) ≤ 2*Z) :
    F.loss a b I ≤ m*(2*Z + F.removals a b I) := by
  have hm : 0 ≤ m := (F.pos 0).le.trans (hw 0)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hg (le_refl (F.removals a b I))) hm)
  rw [removals,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  let g := F.removal a b I i
  have h : 0 ≤ g + max 0 (-g) := by linarith only [le_max_right 0 (-g)]
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (le_max_left 0 (-g)))
    (F.pos i).le).trans (mul_le_mul_of_nonneg_right (hw i) h)

lemma exchange_negative {I : Finset ι} {a b m Z ε : ℝ}
    (hmax : ∀ J : Finset ι, J.card = I.card → F.score a J ≤ F.score a I)
    (hw : ∀ i, F.w i ≤ m) (he : F.W I ≤ ε) (hb : 1 ≤ b) (ha : 0 ≤ a)
    (hz : 0 ≤ Z) (hg : (∑ i ∈ I, F.removal a b I i) ≤ 2*Z) :
    (1-ε)*F.removals a b I ≤
      (b-1)*((I.card:ℝ)*|F.Y I|+(∑ i ∈ I, |F.y i|)) + b*ε*(∑ i ∈ I, |F.y i|) +
      I.card*(m*(2*Z+F.removals a b I)+b*(m*max 0 (-F.Y I))) +
      m*(∑ i ∈ I, ∑ j ∈ I, |F.H i j|) := by
  have hm : 0 ≤ m := (F.pos 0).le.trans (hw 0)
  have hn : 0 ≤ F.removals a b I := sum_nonneg fun _ _ => le_max_left _ _
  have hw₀ : 0 ≤ F.W I := sum_nonneg fun i _ => (F.pos i).le
  have he₀ := hw₀.trans he
  have hb₀ := zero_le_one.trans hb
  have hb₁ := sub_nonneg.mpr hb
  have hi (i : ι) (hi : i ∈ I) : (1-ε)*max 0 (-F.removal a b I i) ≤
      (b-1)*(|F.Y I|+|F.y i|) + b*ε*|F.y i| +
      (m*(2*Z+F.removals a b I)+b*(m*max 0 (-F.Y I))) +
      m*(∑ j ∈ I, |F.H i j|) := by
    have hstar : -(m*(∑ j ∈ I, |F.H i j|)) ≤ ∑ j ∈ I, F.w j*F.H i j := by
      rw [mul_sum,← sum_neg_distrib]
      exact sum_le_sum fun j _ => by
        linarith only [mul_le_mul_of_nonneg_right (hw j) (abs_nonneg (F.H i j)),
          mul_le_mul_of_nonneg_left (neg_le_abs (F.H i j)) (F.pos j).le]
    rcases le_total (-F.removal a b I i) 0 with hh | hh
    · rw [max_eq_left hh,mul_zero]
      have hs : 0 ≤ ∑ j ∈ I, |F.H i j| := sum_nonneg fun _ _ => abs_nonneg _
      positivity
    rw [max_eq_right hh]
    have hy : F.Y I-F.y i ≤ |F.Y I|+|F.y i| := by
      linarith only [le_abs_self (F.Y I),neg_le_abs (F.y i)]
    have hy' : F.W I * F.y i ≤ ε * |F.y i| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hw₀).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))
    linarith only [F.removal_bound hi a b hmax,F.weighted_loss_bound I hw hg,hstar,
      mul_le_mul_of_nonneg_left hy hb₁,mul_le_mul_of_nonneg_left hy' hb₀,
      mul_le_mul_of_nonneg_left (F.V_lower I hw) hb₀,mul_nonneg ha F.V_nonneg,
      mul_le_mul_of_nonneg_right he hh]
  have h := sum_le_sum hi
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,sum_add_distrib,
    sum_const,nsmul_eq_mul,← mul_sum,sum_const,nsmul_eq_mul,← mul_sum] at h
  exact h

/-- Numerical part of the extension budget. Here `G` is total negative
removal cost and `L` is the weighted removal score. -/
lemma removal_numbers {r q m ε b Z Y D Yneg A G L : ℝ}
    (hrq : r ≤ q) (hq : 4 ≤ q) (hm : 0 ≤ m) (he : ε = q*m)
    (he' : ε ≤ 0.001) (hb : b = 1+5*ε) (hz : 0 ≤ Z) (hn : 0 ≤ G)
    (hy : q*Y ≤ 5*Z) (hy₀ : 0 ≤ Y) (hd : D ≤ 3*Z) (hy' : q*Yneg ≤ Z) (hn' : 0 ≤ Yneg)
    (ha : A ≤ 51*q*Z) (hl : L ≤ m*(2*Z+G))
    (hg : (1-ε)*G ≤ (b-1)*(r*Y+D) + b*ε*D + r*(m*(2*Z+G)+b*(m*Yneg)) + m*A) :
    G ≤ 0.10*Z ∧ L ≤ 2.1*m*Z := by
  have hq₀ : 0 ≤ q := by linarith
  have he₀ : 0 ≤ ε := by rw [he]; exact mul_nonneg hq₀ hm
  have hb₀ : 0 ≤ b := by linarith
  have hb' : b ≤ 1.005 := by linarith
  have h₁ : (b-1)*(r*Y+D) ≤ 40*ε*Z := by
    have h : r*Y+D ≤ 8*Z := by linarith only [mul_le_mul_of_nonneg_right hrq hy₀,hy,hd]
    rw [hb]; linarith only [mul_le_mul_of_nonneg_left h he₀]
  have h₂ : b*ε*D ≤ 3.015*ε*Z := by
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hb₀ he₀),
      mul_le_mul_of_nonneg_right hb' (mul_nonneg he₀ hz)]
  have h₃ : r*(m*(2*Z+G)+b*(m*Yneg)) ≤ ε*(2*Z+G)+1.005*ε*Z := by
    have hY : Yneg ≤ Z := by linarith only [hy',mul_le_mul_of_nonneg_right hq hn',hn']
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hrq
        (show 0 ≤ m*(2*Z+G)+b*(m*Yneg) by positivity),
      mul_le_mul_of_nonneg_left hY (mul_nonneg (mul_nonneg hq₀ hm) hb₀),
      mul_le_mul_of_nonneg_right hb' (mul_nonneg (mul_nonneg hq₀ hm) hz)]
  have h₄ : m*A ≤ 51*ε*Z := by rw [he]; linarith only [mul_le_mul_of_nonneg_left ha hm]
  have h₅ : G ≤ 0.10*Z := by
    linarith only [hg,h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_right he' hz,
      mul_le_mul_of_nonneg_right he' hn,hz]
  exact ⟨h₅,by linarith only [hl,mul_le_mul_of_nonneg_left h₅ hm]⟩

end PachSelection.FacetWeights
