module

public import PachSplitNorm
public import PachSplitOrder

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open FacetWeights Split Orthant Real
variable {n : ℕ}

/-- Theorem 11, sharpness of the global stability order. For every
`N=n+2 ≥ 5` there is an actual simplex in dimension `N-1` whose full
Gram distance lies in `[1,3]` and whose normalized angle deficit per
unit distance lies between `1/N²` and `24/N²`. -/
theorem triple_sharp (hn : 3 ≤ n) (hP : Plackett (Fin (n+2))) :
    ∃ U : FacetSimplex n, 1 ≤ U.weights.distance ∧ U.weights.distance ≤ 3 ∧
      3/((n:ℝ)+2)^2 ≤ U.tripleDeficit hn ∧ U.tripleDeficit hn ≤ 24/((n:ℝ)+2)^2 ∧
      1/((n:ℝ)+2)^2 ≤ U.tripleDeficit hn / U.weights.distance ∧
      U.tripleDeficit hn / U.weights.distance ≤ 24/((n:ℝ)+2)^2 := by
  cases n with
  | zero => omega
  | succ m =>
    have hm : 2 ≤ m := by omega
    obtain ⟨T,hT⟩ := regular_exists m
    have hs : 0 < s (m+1) := by unfold s; positivity
    have hs' : s (m+1) ≤ 1 := by unfold s; rw [div_le_one (by positivity)]; simp; positivity
    let t := √(s (m+1)/2)
    let c := √(1-s (m+1)/2)
    have ht : 0 < t := sqrt_pos_of_pos (by positivity)
    have hc : 0 < c := sqrt_pos_of_pos (by linarith)
    have h : 2*t^2 = s (m+1) := by unfold t; rw [sq_sqrt (by positivity)]; ring
    have hu : c^2+t^2 = 1 := by unfold c; rw [sq_sqrt (by linarith)]; linarith only [h]
    let U := Split.simplex T hc ht hu
    have h₁ : 1 ≤ U.weights.distance := distance_one T hc ht hu h
    have h₂ : U.weights.distance ≤ 3 := distance_upper T hm hT hc ht hu h
    have hd : 0 < U.weights.distance := zero_lt_one.trans_le h₁
    have he : U.tripleDeficit hn = _ := exact_deficit T hm hP hT hc ht hu h
    have h₃ := split_order hm
    rw [← he] at h₃
    rw [Nat.cast_succ,show (m:ℝ)+1+2 = m+3 by ring]
    refine ⟨U,h₁,h₂,h₃.1,h₃.2,?_,?_⟩
    · rw [le_div_iff₀ hd]
      refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 1/((m:ℝ)+3)^2)).trans ?_
      rw [div_mul_eq_mul_div,one_mul]
      exact h₃.1
    · rw [div_le_iff₀ hd]
      exact h₃.2.trans (le_mul_of_one_le_right (by positivity) h₁)

/-- No dimension-uniform lower stability coefficient can grow faster
than a constant times `N⁻²` in the actual angle normalization. -/
theorem triple_coefficient_upper (hn : 3 ≤ n) (hP : Plackett (Fin (n+2))) {b : ℝ}
    (h : ∀ T : FacetSimplex n, b*T.weights.distance ≤ benchmark hn-T.minimumAngle hn) :
    b ≤ 6/(π*((n:ℝ)+2)^2) := by
  obtain ⟨T,h₁,_,_,_,_,hu⟩ := triple_sharp hn hP
  have hd := zero_lt_one.trans_le h₁
  have he : 4*π*b ≤ 24/((n:ℝ)+2)^2 := by
    refine le_trans ?_ hu
    rw [le_div_iff₀ hd,mul_assoc,tripleDeficit]
    exact mul_le_mul_of_nonneg_left (h T) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at he
  linarith only [he]

end PachSelection.FacetSimplex
