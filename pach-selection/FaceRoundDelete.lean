module

public import FaceSignedBlocks

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} [DecidableEq ι] {X : ι → ι → ℝ} {b : ℝ} {q : ℕ}

def mass (X : ι → ι → ℝ) (I : Finset ι) := ∑ i ∈ I, ∑ j ∈ I, X i j

def SmallBlocks (X : ι → ι → ℝ) (q : ℕ) (b : ℝ) :=
  ∀ I : Finset ι, I.card ≤ q → mass X I ≤ b*I.card

lemma erase_mass (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) (I : Finset ι) {k : ι} (hk : k ∈ I) :
    mass X (I.erase k) = mass X I-2*(∑ j ∈ I, X k j) := by
  have he (i : ι) : (∑ j ∈ I.erase k, X i j) = (∑ j ∈ I, X i j)-X k i := by
    rw [hs k i,← sum_erase_add _ _ hk,add_sub_cancel_right]
  unfold mass
  simp only [he,sum_sub_distrib]
  rw [← sum_erase_add I (fun i => ∑ j ∈ I, X i j) hk,← sum_erase_add I (X k) hk,hd,add_zero]
  ring

lemma deletion_total (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0) (I : Finset ι) :
    (∑ k ∈ I, mass X (I.erase k)) = ((I.card:ℝ)-2)*mass X I := by
  rw [sum_congr rfl (fun k hk => erase_mass hs hd I hk),sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  unfold mass; ring

omit [DecidableEq ι] in
lemma SmallBlocks.extend (h : SmallBlocks X q b) (hs : ∀ i j, X i j = X j i)
    (hd : ∀ i, X i i = 0) (hq : 2 ≤ q) (I : Finset ι) (hi : q ≤ I.card) :
    ((q:ℝ)-1)*mass X I ≤ b*I.card*((I.card:ℝ)-1) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases hi.eq_or_lt with e|e
    · have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
      rw [← e,mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [e] using h I e.ge) (by linarith only [hq'])
    have hh (k : ι) (hk : k ∈ I) : ((q:ℝ)-1)*mass X (I.erase k) ≤ b*((I.card:ℝ)-1)*((I.card:ℝ)-2) := by
      have h₀ := ih _ (erase_ssubset hk) (by rw [card_erase_of_mem hk]; omega)
      rw [card_erase_of_mem hk,Nat.cast_sub (by omega : 1 ≤ I.card),Nat.cast_one,
        show (I.card:ℝ)-1-1 = I.card-2 by ring] at h₀
      exact h₀
    have ht := sum_le_sum hh
    rw [← mul_sum,deletion_total hs hd,sum_const,nsmul_eq_mul] at ht
    have hp : (2:ℝ) < I.card := by exact_mod_cast hq.trans_lt e
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hp)
    linarith only [ht]

omit [DecidableEq ι] in
lemma SmallBlocks.twice (h : SmallBlocks X q b) (hs : ∀ i j, X i j = X j i)
    (hd : ∀ i, X i i = 0) (hq : 2 ≤ q) (hb : 0 ≤ b) {m : ℕ} (hm : m ≤ q)
    (I : Finset ι) (hi : I.card ≤ 2*m) : mass X I ≤ 6*b*m := by
  have h₁ : (I.card:ℝ) ≤ 2*m := by exact_mod_cast hi
  rcases le_total I.card q with h₀|h₀
  · refine (h I h₀).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₁ hb,mul_nonneg hb (Nat.cast_nonneg m)]
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hm' : (m:ℝ) ≤ q := by exact_mod_cast hm
  have h₂ : (I.card:ℝ)-1 ≤ 3*((q:ℝ)-1) := by linarith only [h₁,hq',hm']
  apply le_of_mul_le_mul_left _ (by linarith only [hq'] : 0 < (q:ℝ)-1)
  refine (h.extend hs hd hq I h₀).trans ?_
  have hu := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ b*I.card by positivity)
  have hv := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ b*((q:ℝ)-1) from mul_nonneg hb (by linarith only [hq']))
  linarith only [hu,hv]

end PachSelection.GramLift.Rounding
