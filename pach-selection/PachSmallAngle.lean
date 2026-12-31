module

public import PachSmallDerivative
public import PachAngleMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)

def smallPrimitive (I : Finset ι) (t : ℝ) :=
  (1-2/π*s n)*F.S I*t - 2/π*t^2*((0.0255+F.chargeRate I)*F.B I) - (0.022*t+0.030*t^3)*F.B I

lemma smallPrimitive_deriv (I : Finset ι) (t : ℝ) :
    HasDerivAt (F.smallPrimitive I) (F.smallRate I t) t := by
  have h := hasDerivAt_id' t
  have he := ((h.const_mul ((1-2/π*s n)*F.S I)).sub
    (((h.pow 2).const_mul (2/π)).mul_const ((0.0255+F.chargeRate I)*F.B I))).sub
      (((h.const_mul 0.022).add ((h.pow 3).const_mul 0.030)).mul_const (F.B I))
  convert he using 1
  · rfl
  · unfold smallRate
    ring

theorem selected_angle (hP : Plackett ι) (hN : 140 ≤ n+2) (hm : F.M ≤ 0.051)
    {I : Finset ι} (hc : I.card = 4) (hp : Positive I F.covariance) (hB : 0 < F.B I)
    (hS : 0.60 / (2.78 * 3) * F.B I < F.S I)
    (hC : F.covered I → 0.60 / (2.78 * 2) * F.B I < F.S I) : F.angle I < regularAngle I := by
  have hr : Positive I (regular n) := by
    have hs : s n ≤ 1/139 := by
      unfold s
      exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast (show 139 ≤ n+1 by omega))
    have h := regular_cost I
    rw [hc,Nat.cast_ofNat] at h
    exact positive_of_cost (fun i _ j _ => regular_symm i j) (by linarith)
  have hn := F.negative_budget hm hc hS
  have hS₀ : 0 ≤ F.S I := (show 0 ≤ 0.60 / (2.78 * 3) * F.B I by positivity).trans hS.le
  have h : F.smallPrimitive I 1-F.smallPrimitive I 0 ≤ dropAt I F.covariance - dropAt I (regular n) := by
    refine dropAt_compare hP hr hp (by simp [regular,covariance]) (fun t ht => ?_)
    exact ⟨_,F.smallPrimitive_deriv I t,F.small_derivative hP hm hc hn hS₀ ht
      (positive_segment_closed hr hp ht)⟩
  have hg := F.small_gap hN hB hS hC
  apply F.ratio_lt_angle
  apply lt_of_mul_lt_mul_left _ pi_pos.le
  unfold smallPrimitive dropAt at h
  linarith only [h,hg]

end PachSelection.FacetWeights

namespace PachSelection.FacetSimplex
open Orthant FacetWeights
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- Strict comparison in the remaining small-correlation regime, with
positive definiteness supplied by the actual simplex, not a cost assumption. -/
theorem minimum_four_small (hP : Plackett ι) (hN : 140 ≤ n+2) (hm : T.weights.M ≤ 0.051)
    (hn : ¬T.Regular) :
    T.minimumAngle (q := 4) (by omega) < benchmark (q := 4) (n := n) (by omega) := by
  obtain ⟨I,hc,hB,hS,hC⟩ := T.weights.four_selection hN hm (T.nonflat hn)
  rw [benchmark_eq _ hc]
  apply (T.minimum_le _ hc).trans_lt
  rw [T.internalAngle_eq]
  exact T.weights.selected_angle hP hN hm hc (T.gram_positive I (by omega)) hB hS hC

end PachSelection.FacetSimplex
