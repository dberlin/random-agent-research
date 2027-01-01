module

public import FaceRegularFormula

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Real Finset Orthant.HalfNormal
variable {n q r : ℕ}

lemma normalizer_compare {h : ℝ} (hh : 0 < h) (hr : r ≤ q) (hqn : q ≤ n) :
    (√(2*π))^q*√(h/((n:ℝ)+2)) ≤ 2^r*unitMass^r*((√(2*π))^(q-r)*√(h/(((n-r:ℕ):ℝ)+2))) := by
  have h₀ : (0:ℝ) < ((n-r:ℕ):ℝ)+2 := by positivity
  have h₁ : ((n-r:ℕ):ℝ)+2 ≤ (n:ℝ)+2 := by
    rw [Nat.cast_sub (hr.trans hqn)]
    linarith only [show (0:ℝ) ≤ r by positivity]
  have h₂ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hh.le h₀ h₁)
  have he : (2:ℝ)^r*unitMass^r*(√(2*π))^(q-r) = (√(2*π))^q := by
    rw [← mul_pow,unitMass,show 2*(√(2*π)/2) = √(2*π) by ring,← pow_add,Nat.add_sub_of_le hr]
  rw [← mul_assoc _ ((√(2*π))^(q-r)),he]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

theorem benchmark_ratio (hqn : q ≤ n) (hr : r ≤ q) :
    exp (-((q:ℝ)/((n:ℝ)+2-q))*r)*benchmark (Nat.sub_le_sub_right hqn r) ≤
      (2:ℝ)^r*benchmark hqn := by
  let h := (n:ℝ)+2-q
  have hh : 0 < h := by unfold h; linarith only [show (q:ℝ) ≤ n by exact_mod_cast hqn]
  have he : h+((q-r:ℕ):ℝ) = ((n-r:ℕ):ℝ)+2 := by
    rw [Nat.cast_sub hr,Nat.cast_sub (hr.trans hqn)]
    unfold h; ring
  have hm := mass_ratio (κ := Fin (q-r)) (τ := Fin q) hh (Fintype.card_fin _) (Fintype.card_fin _) (Nat.sub_add_cancel hr)
  have hd := normalizer_compare hh hr hqn
  rw [benchmark_formula (Nat.sub_le_sub_right hqn r) hh he,benchmark_formula hqn hh (by unfold h; ring),
    ← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  let b := (√(2*π))^(q-r)*√(h/(((n-r:ℕ):ℝ)+2))
  refine le_trans (mul_le_mul_of_nonneg_left hd (mul_nonneg (exp_pos _).le (mass_nonneg _ _))) ?_
  have hu := mul_le_mul_of_nonneg_right hm (show 0 ≤ (2:ℝ)^r*b by unfold b; positivity)
  unfold b at hu
  convert hu using 1 <;> ring

end PachSelection.FacetSimplex
