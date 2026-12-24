module
public import WeightedWave
public import Recovery
@[expose] public section
namespace PartialComposition.Spectral
open Finset Complex
open scoped Classical
noncomputable section
namespace Pair
variable {Ω I : Type} [Fintype Ω] {x : I → Ω → ℝ} {h : Promise Ω} {k : ℕ}
variable (B : Pair x h k)

private theorem side_support (s : Bool) (y : Ω) (q : h y ≠ some s) : B.side s y = 0 := by
  cases s
  · exact B.right y q
  · exact B.left y q

theorem cross_start (s t : Bool) (y : Ω) : B.crossWave s t 1 y =
    if s = t then (B.selected s y : ℂ) else 0 := by
  rw [crossWave, inv_one, wave_one, wave_one]
  by_cases a : s = t
  · subst t; cases s <;> simp [side, selected, sq]
  rw [ite_eq_right a]
  by_cases b : h y = some s
  · rw [B.side_support t y (by simpa [b] using a), ofReal_zero, mul_zero]
  · rw [B.side_support s y b, ofReal_zero, zero_mul]

theorem cross_deriv (s t : Bool) (y : Ω) : HasDerivAt (fun z => B.crossWave s t z y)
    ((B.rate : ℂ) * ((B.selected t y : ℂ) - B.selected s y)) 1 := by
  convert (B.wave_deriv (B.side s) y).fun_mul (B.wave_back (B.side t) y) using 1
  · rfl
  simp only [inv_one, wave_one]
  have l := congrArg Complex.ofReal (B.eigenL y)
  have r := congrArg Complex.ofReal (B.eigenR y)
  push_cast at l r
  cases s <;> cases t <;> simp only [side, selected, Bool.false_eq_true, ite_false, ite_true, ofReal_pow]
  · ring
  · linear_combination r - l
  · linear_combination l - r
  · ring
end Pair

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
variable {g : (i : ι) → Promise (Cube (J i))} {r : ι → ℕ} {D : ℕ}
variable (P : Waves g r) (p : Blocks J → ℝ)

/-- Only the off-diagonal rectangle is used, so the direction is unique. -/
def adjacency (w : ι → ℝ) (s t : Cube ι) :=
  ∑ i, if ∀ j, j ≠ i → s j = t j then w i else 0

private theorem one_direction (s t : Cube ι) (x : Blocks J) (i : ι) :
    (∏ j ∈ univ.erase i, (P j).crossWave (s j) (t j) 1 (x j)) *
      ((P i).rate * (((P i).selected (t i) (x i) : ℂ) - (P i).selected (s i) (x i))) =
    (if ∀ j, j ≠ i → s j = t j then ((P i).rate : ℂ) else 0) *
      (((∏ j, (P j).selected (t j) (x j) : ℝ) : ℂ) - (∏ j, (P j).selected (s j) (x j) : ℝ)) := by
  by_cases e : ∀ j, j ≠ i → s j = t j
  · rw [ite_eq_left e, ofReal_prod, ofReal_prod]
    have a (b : Cube ι) (l : ∀ j, j ≠ i → s j = b j) :
        (∏ j, ((P j).selected (b j) (x j) : ℂ)) =
        (∏ j ∈ univ.erase i, (P j).crossWave (s j) (t j) 1 (x j)) * (P i).selected (b i) (x i) := by
      rw [← prod_erase_mul _ (fun j => ((P j).selected (b j) (x j) : ℂ)) (mem_univ i)]
      congr 1; apply prod_congr rfl; intro j hj
      have n := (mem_erase.mp hj).1
      rw [Pair.cross_start, ite_eq_left (e j n), l j n]
    rw [a t e, a s (fun _ _ => rfl)]; ring
  · rw [ite_eq_right e, zero_mul]
    push Not at e; obtain ⟨j,n,b⟩ := e
    rw [prod_eq_zero (mem_erase.mpr ⟨n,mem_univ j⟩) (by rw [Pair.cross_start, ite_eq_right b]), zero_mul]

theorem entry_deriv (s t : Cube ι) : HasDerivAt (entry P p s t)
    ((adjacency (fun i => (P i).rate) s t * (average P p t - average P p s) : ℝ) : ℂ) 1 := by
  have d (x : Blocks J) := (HasDerivAt.fun_finsetProd (u := univ) fun i _ =>
    (P i).cross_deriv (s i) (t i) (x i)).const_mul (p x : ℂ)
  convert HasDerivAt.fun_sum (u := univ) (fun x _ => d x) using 1
  · rfl
  simp only [smul_eq_mul, one_direction, ← sum_mul, average, adjacency, ofReal_mul, ofReal_sub,
    ofReal_sum, apply_ite Complex.ofReal, ofReal_zero, ← sum_sub_distrib]
  rw [mul_sum]; apply sum_congr rfl; intro x _; ring

def form (w : ι → ℝ) (u v : Cube ι → ℝ) :=
  ∑ s, ∑ t, u s * v t * adjacency w s t * (average P p t - average P p s)

theorem matrixCoeff_deriv (u v : Cube ι → ℝ) : HasDerivAt (matrixCoeff P p u v)
    (form P p (fun i => (P i).rate) u v : ℂ) 1 := by
  simp only [form, ofReal_sum, ofReal_mul, ofReal_sub, mul_assoc]
  apply HasDerivAt.fun_sum; intro s _; apply HasDerivAt.fun_sum; intro t _
  simpa only [ofReal_mul, ofReal_sub, mul_assoc] using
    (entry_deriv P p s t).const_mul ((u s : ℂ) * v t)

theorem average_margin {f : Promise (Cube ι)} (h : Approx (blocks J) (composition f g) D p (1/3))
    (s : Cube ι) (b : Bool) (l : f s = some b) : 1/3 ≤ sgn b * average P p s := by
  let W := fun x : Blocks J => ∏ i, (P i).selected (s i) (x i)
  have mass : ∑ x, W x = 1 := by
    unfold W; rw [← Fintype.prod_sum (fun i y => (P i).selected (s i) y)]
    exact prod_eq_one fun i _ => (P i).selected_total _
  unfold average; rw [mul_sum]
  calc
    _ = ∑ x, (1/3) * W x := by rw [← mul_sum, mass, mul_one]
    _ ≤ _ := by
      apply sum_le_sum; intro x _; rw [← mul_assoc]
      by_cases e : complete g x s
      · apply mul_le_mul_of_nonneg_right (h.2.2 x b ((complete_value f e).trans l))
        apply prod_nonneg; intro i _; unfold Pair.selected; split <;> exact sq_nonneg _
      unfold complete at e; push Not at e; obtain ⟨i,n⟩ := e
      have z : W x = 0 := prod_eq_zero (mem_univ i) ((P i).selected_support _ _ n)
      change _ ≤ _ * W x; rw [z, mul_zero, mul_zero]

#check entry_deriv
#print axioms entry_deriv
#check matrixCoeff_deriv
#print axioms matrixCoeff_deriv
#check average_margin
#print axioms average_margin
end
end PartialComposition.Spectral
