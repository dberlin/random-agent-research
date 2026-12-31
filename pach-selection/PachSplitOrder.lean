module

public import PachArcsineBounds
public import PachFacetChoice

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex.Split
open Orthant FacetWeights Real

lemma small_arc_slope {x : ℝ} (h : 0 ≤ x) (hx : x ≤ 1/2) :
    1 ≤ (√(1-x^2))⁻¹ ∧ (√(1-x^2))⁻¹ ≤ 2 := by
  have h₁ : 1/2 ≤ √(1-x^2) := le_sqrt_of_sq_le (by nlinarith)
  have h₂ : √(1-x^2) ≤ 1 := by
    exact (sqrt_le_sqrt (sub_le_self 1 (sq_nonneg x))).trans_eq sqrt_one
  have h₃ : 0 < √(1-x^2) := by linarith only [h₁]
  rw [← one_div,le_div_iff₀ h₃,div_le_iff₀ h₃]
  constructor <;> linarith only [h₁,h₂]

lemma small_arc_step {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) :
    b-a ≤ arcsin b-arcsin a ∧ arcsin b-arcsin a ≤ 2*(b-a) := by
  have hp (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 ≤ x ∧ x ≤ 1/2 := ⟨ha.trans hx.1,hx.2.trans hb⟩
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : HasDerivAt arcsin (√(1-x^2))⁻¹ x := by
    have hh := hp x hx
    rw [← one_div]
    exact hasDerivAt_arcsin (by linarith) (by linarith)
  constructor
  · have h : arcsin a-a ≤ arcsin b-b := by
      apply endpoint_comparison (f := fun x => arcsin x-x) hab
      intro x hx
      exact ⟨_,sub_nonneg.mpr (small_arc_slope (hp x hx).1 (hp x hx).2).1,
        (hd x hx).sub (hasDerivAt_id' x)⟩
    linarith only [h]
  · have h : 2*a-arcsin a ≤ 2*b-arcsin b := by
      apply endpoint_comparison (f := fun x => 2*x-arcsin x) hab
      intro x hx
      refine ⟨_,?_,((hasDerivAt_id' x).const_mul 2).sub (hd x hx)⟩
      linarith only [(small_arc_slope (hp x hx).1 (hp x hx).2).2]
    linarith only [h]

/-- With `N=n+3` facets, the exact three-sign excess of the tilted
example is bounded above and below by universal multiples of `1/N²`. -/
lemma split_order {n : ℕ} (hn : 2 ≤ n) :
    3/((n:ℝ)+3)^2 ≤ 3*(arcsin (s n)-arcsin (s (n+1))) ∧
    3*(arcsin (s n)-arcsin (s (n+1))) ≤ 24/((n:ℝ)+3)^2 := by
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ : 0 ≤ s (n+1) := by unfold s; positivity
  have h₂ : s (n+1) ≤ s n := by
    unfold s
    rw [Nat.cast_succ]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have h₃ : s n ≤ 1/2 := by rw [s,div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  obtain ⟨hl,hu⟩ := small_arc_step h₁ h₂ h₃
  have he : s n-s (n+1) = 1/(((n:ℝ)+1)*((n:ℝ)+2)) := by
    unfold s
    rw [Nat.cast_succ]
    field_simp
    ring
  rw [he] at hl hu
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 3))
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · refine (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 3)).trans ?_
    rw [← mul_assoc,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

end PachSelection.FacetSimplex.Split
