module

public import ArcStability
public import ArcTilt

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Orthant FacetWeights Split
variable {n : ℕ}

/-- The obstruction is realized at positive tilt, not a limiting singular
    configuration. The number of facets is `n+2`. -/
theorem tilt_example (hn : 3 ≤ n) :
    ∃ U : FacetSimplex n, 1 ≤ U.weights.distance ∧ U.weights.distance ≤ 3 ∧
      3/((n:ℝ)+2)^2 ≤ U.tripleDeficit hn ∧ U.tripleDeficit hn ≤ 24/((n:ℝ)+2)^2 := by
  cases n with
  | zero => omega
  | succ m =>
    obtain ⟨T,reg⟩ := regular_exists m
    have hm : 2 ≤ m := by omega
    have hs : 0 < s (m+1) := by unfold s; positivity
    have hs' : s (m+1) ≤ 1 := by unfold s; rw [div_le_one (by positivity)]; simp; positivity
    let t := √(s (m+1)/2)
    let c := √(1-s (m+1)/2)
    have ht : 0 < t := sqrt_pos_of_pos (by positivity)
    have hc : 0 < c := sqrt_pos_of_pos (by linarith)
    have h : 2*t^2 = s (m+1) := by unfold t; rw [sq_sqrt (by positivity)]; ring
    have hu : c^2+t^2 = 1 := by unfold c; rw [sq_sqrt (by linarith)]; linarith only [h]
    refine ⟨Split.simplex T hc ht hu,distance_one T hc ht hu h,distance_upper T hm reg hc ht hu h,?_⟩
    rw [tilted_loss T hm reg hc ht hu h,Nat.cast_succ,show (m:ℝ)+1+2 = m+3 by ring]
    exact split_order hm

def slopes (hn : 3 ≤ n) : Set ℝ :=
  {b | ∀ T : FacetSimplex n, b*T.weights.distance ≤ benchmark hn-T.minimumAngle hn}

lemma slope_upper (hn : 3 ≤ n) : 6/(π*((n:ℝ)+2)^2) ∈ upperBounds (slopes hn) := by
  intro b hb
  obtain ⟨U,hd,_,_,hu⟩ := tilt_example hn
  by_cases hb' : b ≤ 0
  · exact hb'.trans (by positivity)
  have h := (le_mul_of_one_le_right (le_of_not_ge hb') hd).trans (hb U)
  rw [le_div_iff₀ (by positivity)]
  rw [tripleDeficit,le_div_iff₀ (by positivity)] at hu
  linarith only [hu,mul_le_mul_of_nonneg_left h (show 0 ≤ π*((n:ℝ)+2)^2 by positivity)]

/-- The best coefficient actually works for every simplex. It has the
    stated inverse-square order with explicit constants on both sides. -/
theorem optimal_coefficient (hn : 3 ≤ n) :
    IsGreatest (slopes hn) (sSup (slopes hn)) ∧
    tripleSlack n^2/(744*π*((n:ℝ)+2)^2) ≤ sSup (slopes hn) ∧
    sSup (slopes hn) ≤ 6/(π*((n:ℝ)+2)^2) := by
  have h : tripleSlack n^2/(744*π*((n:ℝ)+2)^2) ∈ slopes hn := fun T => T.global_stability hn
  have low : (slopes hn).Nonempty := ⟨_,h⟩
  have top : BddAbove (slopes hn) := ⟨_,slope_upper hn⟩
  refine ⟨⟨?_,fun _ hb => le_csSup top hb⟩,le_csSup top h,csSup_le low (slope_upper hn)⟩
  intro T
  have hd := T.weights.distance_nonneg
  rcases hd.eq_or_lt with e|e
  · have h₀ := h T
    rw [← e,mul_zero] at h₀ ⊢
    exact h₀
  rw [← le_div_iff₀ e]
  exact csSup_le low fun _ hb => (le_div_iff₀ e).mpr (hb T)

end PachSelection.FacetSimplex
