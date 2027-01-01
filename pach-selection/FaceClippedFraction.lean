module

public import FaceClippedEnergy
public import FaceRoundDelete

@[expose] public section
noncomputable section
namespace PachSelection.GramLift.Rounding
open Finset
variable {ι : Type} {X : ι → ι → ℝ} {q : ℕ} {v : ι → ℝ}

theorem weighted_delete (hs : ∀ i j, X i j = X j i) (hd : ∀ i, X i i = 0)
    (hq : 2 ≤ q) (hv : ∀ I : Finset ι, I.card ≤ q → mass X I ≤ ∑ i ∈ I, v i)
    (I : Finset ι) (hi : q ≤ I.card) :
    ((q:ℝ)-1)*mass X I ≤ ((I.card:ℝ)-1)*(∑ i ∈ I, v i) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases hi.eq_or_lt with e|e
    · have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
      rw [← e]
      exact mul_le_mul_of_nonneg_left (hv I e.ge) (by linarith only [hq'])
    have hh (k : ι) (hk : k ∈ I) : ((q:ℝ)-1)*mass X (I.erase k) ≤
        ((I.card:ℝ)-2)*((∑ i ∈ I, v i)-v k) := by
      have h₀ := ih _ (erase_ssubset hk) (by rw [card_erase_of_mem hk]; omega)
      rw [card_erase_of_mem hk,Nat.cast_sub (by omega : 1 ≤ I.card),Nat.cast_one,
        show (I.card:ℝ)-1-1 = I.card-2 by ring] at h₀
      rw [← sum_erase_add I v hk,add_sub_cancel_right]
      exact h₀
    have ht := sum_le_sum hh
    rw [← mul_sum,deletion_total hs hd,← mul_sum,sum_sub_distrib,sum_const,nsmul_eq_mul] at ht
    have hp : (2:ℝ) < I.card := by exact_mod_cast hq.trans_lt e
    apply le_of_mul_le_mul_right _ (sub_pos.mpr hp)
    linarith only [ht]

end PachSelection.GramLift.Rounding

namespace PachSelection.FacetWeights.Clipped
open Finset GramLift.Rounding
variable {n q : ℕ} {F : FacetWeights n}
local notation "ι" => Fin (n+2)

lemma restricted_fraction (hq : 2 ≤ q) (hqn : q ≤ n) (h : Restricted q 0.0001 F.signedEntry) :
    fraction n q ≤ 0.0002 := by
  obtain ⟨C⟩ := exists_clipped F (by omega : 0 < q) hqn
  let X := fun i j => C.a i*F.signedEntry i j*C.a j
  have hs (i j) : X i j = X j i := by unfold X; rw [F.signed_symm]; ring
  have hd (i) : X i i = 0 := by simp [X,signedEntry]
  have he (I : Finset ι) (hi : I.card ≤ q) : GramLift.Rounding.mass X I ≤ ∑ i ∈ I, 0.0001*C.a i^2 := by
    rw [← mul_sum]
    exact (le_abs_self _).trans (h I hi C.a)
  have hh := weighted_delete hs hd hq he univ (by simp; omega)
  have hmass : GramLift.Rounding.mass X univ = ∑ i, C.a i^2 := by
    change form F C.a C.a = _
    simpa only [← sq] using C.eigen_form C.a
  rw [hmass,← mul_sum,card_univ,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat] at hh
  have hp : 0 < ∑ i, C.a i^2 := sum_pos (fun i _ => pow_pos (C.a_pos i) _) univ_nonempty
  rw [← mul_assoc] at hh
  have hu := le_of_mul_le_mul_right hh hp
  have hq' : (2:ℝ) ≤ q := by exact_mod_cast hq
  rw [fraction,div_le_iff₀ (by positivity)]
  linarith only [hu,hq']

end PachSelection.FacetWeights.Clipped
