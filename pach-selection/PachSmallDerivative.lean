module

public import PachSmallEdge
public import PachSmallPairs

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))} {i j k l : Fin (n+2)} {t : ℝ}

lemma opposite_total (hm : F.M ≤ 0.051) (hc : I.card = 4) (hn : F.B I-F.S I ≤ 0.237)
    (hS : 0 ≤ F.S I) (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    F.H i j*F.H k l + F.H i k*F.H j l + F.H j k*F.H i l ≤ (0.0255+F.chargeRate I)*F.B I := by
  have h₁ := F.opposite_charge hm hc hn hi hj hk hl hij hik hil hjk hjl hkl
  have h₂ := F.opposite_charge hm hc hn hi hk hj hl hik hij hil hjk.symm hkl hjl
  have h₃ := F.opposite_charge hm hc hn hj hk hi hl hjk hij.symm hjl hik.symm hkl hil
  obtain ⟨h₄,h₅⟩ := F.signed_four hc hi hj hk hl hij hik hil hjk hjl hkl
  have hr : 0 ≤ F.chargeRate I := by unfold chargeRate; split <;> norm_num
  simp only [down_eq] at h₁ h₂ h₃
  linarith only [h₁,h₂,h₃,h₅,mul_nonneg hr hS,congrArg (fun u => F.chargeRate I*u) h₄,
    congrArg (fun u => F.chargeRate I*u) h₅]

lemma small_charge_pair (x y s t : ℝ) :
    smallCharge t x (s+t*y) + smallCharge t y (s+t*x) =
      (1-2/π*s)*(x+y) - 2/π*(2*t)*(x*y) - (0.022+0.090*t^2)*(max 0 x+max 0 y) +
      (0.012+0.064*t^2)*(x+y) := by
  have ha (a : ℝ) : |a| = 2*max 0 a - a := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h,max_eq_right h]; ring
    · rw [abs_of_nonpos h,max_eq_left h]; ring
  simp only [smallCharge,ha,down_eq]
  ring

def smallRate (I : Finset ι) (t : ℝ) :=
  (1-2/π*s n)*F.S I - 2/π*(2*t)*((0.0255+F.chargeRate I)*F.B I) - (0.022+0.090*t^2)*F.B I

/-- The small-correlation estimate at every interpolation time, with the
quadratic contribution counted once per opposite pair after integration. -/
theorem small_derivative (hP : Plackett ι) (hm : F.M ≤ 0.051) (hc : I.card = 4)
    (hn : F.B I-F.S I ≤ 0.237) (hS : 0 ≤ F.S I) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : Positive I (segment (regular n) F.covariance t)) :
    F.smallRate I t ≤ -edgeSum I (regular n) F.covariance (segment (regular n) F.covariance t)/2 := by
  obtain ⟨i,j,k,l,hij,hki,hkj,hnot,hI⟩ := four_labels hc
  obtain ⟨hli,hlj,hlk⟩ := (show l ≠ i ∧ l ≠ j ∧ l ≠ k by
    simpa only [mem_insert,mem_singleton,not_or] using hnot)
  have hi : i ∈ I := by simp [hI]
  have hj : j ∈ I := by simp [hI]
  have hk : k ∈ I := by simp [hI]
  have hl : l ∈ I := by simp [hI]
  have h₁ := add_le_add
    (F.small_edge hP hm hc hn ht hp hi hj hk hl hij hki.symm hli.symm hkj.symm hlj.symm hlk.symm)
    (F.small_edge hP hm hc hn ht hp hk hl hi hj hlk.symm hki hkj hli hlj hij)
  have h₂ := add_le_add
    (F.small_edge hP hm hc hn ht hp hi hk hj hl hki.symm hij hli.symm hkj hlk.symm hlj.symm)
    (F.small_edge hP hm hc hn ht hp hj hl hi hk hlj.symm hij.symm hkj.symm hli hlk hki.symm)
  have h₃ := add_le_add
    (F.small_edge hP hm hc hn ht hp hj hk hi hl hkj.symm hij.symm hlj.symm hki hlk.symm hli.symm)
    (F.small_edge hP hm hc hn ht hp hi hl hj hk hli.symm hij hki.symm hlj hlk hkj.symm)
  simp only [ramp,small_charge_pair] at h₁ h₂ h₃
  have hu := F.opposite_total hm hc hn hS hi hj hk hl hij hki.symm hli.symm hkj.symm hlj.symm hlk.symm
  obtain ⟨hs,hb⟩ := F.signed_four hc hi hj hk hl hij hki.symm hli.symm hkj.symm hlj.symm hlk.symm
  have hsym (p q : ι) : segment (regular n) F.covariance t p q = segment (regular n) F.covariance t q p := by
    unfold Orthant.segment
    rw [regular_symm p q,F.covariance_symm p q]
  rw [edgeSum_four hij hki hkj hnot hI regular_symm F.covariance_symm hsym (by simp [regular,covariance])]
  simp only [F.gap_eq,smallRate]
  have ht₀ := ht.1
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left hu (show 0 ≤ 2/π*(2*t) by positivity),
    congrArg (fun u => (1-2/π*s n)*u) hs,congrArg (fun u => (0.022+0.090*t^2)*u) hb,
    congrArg (fun u => (0.012+0.064*t^2)*u) hs,mul_nonneg (show 0 ≤ 0.012+0.064*t^2 by positivity) hS]

end PachSelection.FacetWeights
