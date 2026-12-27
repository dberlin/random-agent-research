module

public import CovOrdered

/-! Arbitrary real halfspaces, both tie conventions, and symmetric thresholds. -/

@[expose] public section
namespace LevelOne.Cov
open Finset Function
open scoped BigOperators
noncomputable section
variable {n : ℕ} {C : ℝ}

def test (θ : ℝ) (tie : Bool) (s : ℝ) : Bool :=
  if tie then (if θ ≤ s then true else false) else (if θ < s then true else false)

theorem test_mono (θ : ℝ) (tie : Bool) : Monotone (test θ tie) := by
  intro a b h
  unfold test
  split_ifs <;> first | decide | linarith

def linear (w : Fin n → ℝ) (x : Cube n) : ℝ := ∑ i, w i * sign (x i)

def halfspace (w : Fin n → ℝ) (θ : ℝ) (tie : Bool) (x : Cube n) : Bool :=
  test θ tie (linear w x)

private theorem linear_swap (w : Fin n → ℝ) (x : Cube n) {i j : Fin n}
    (h : i < j) (hi : x i = true) (hj : x j = false) :
    linear w x - linear w (swap i j x) = 2 * w i - 2 * w j := by
  unfold linear
  rw [← sum_sub_distrib]
  calc
    _ = ∑ k, ((if k = i then 2 * w i else 0) - (if k = j then 2 * w j else 0)) := by
      apply sum_congr rfl
      intro k _
      by_cases a : k = i
      · simp [swap, sign, a, h.ne, hi, hj]; ring
      by_cases b : k = j
      · simp [swap, sign, b, h.ne', hi, hj]; ring
      simp [swap, Equiv.swap_apply_of_ne_of_ne a b, a, b]
    _ = _ := by simp [sum_sub_distrib]

private theorem ordered_halfspace (w : Fin n → ℝ) (θ : ℝ) (tie : Bool)
    (hw : ∀ i, 0 ≤ w i) (ha : Antitone w) : Ordered (halfspace w θ tie) := by
  constructor
  · intro x y h
    apply test_mono
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sign_mono (h i)) (hw i)
  · intro i j h x hi hj
    apply test_mono
    linarith [linear_swap w x h hi hj, ha h.le]

theorem halfspace_unate (w : Fin n → ℝ) (θ : ℝ) (tie : Bool) : UnateOrdered (halfspace w θ tie) := by
  let a := fun i => |w i|
  let σ := Tuple.sortDesc a
  let p := fun i => decide (0 ≤ w i)
  refine ⟨σ,p,?_⟩
  have e : halfspace w θ tie ∘ axes σ p = halfspace (a ∘ σ) θ tie := by
    funext x
    apply congrArg (test θ tie)
    unfold linear
    rw [← Equiv.sum_comp σ (fun i => w i * sign (axes σ p x i))]
    apply sum_congr rfl
    intro i _
    by_cases hi : 0 ≤ w (σ i)
    · simp [axes, a, p, hi, abs_of_nonneg hi]
    · cases hx : x i <;> simp [axes, sign, a, p, hi, hx, abs_of_neg (lt_of_not_ge hi)]
  rw [e]
  exact ordered_halfspace _ _ _ (fun _ => abs_nonneg _) (Tuple.antitone_sortDesc a)

theorem halfspace_covariance (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    (w : Fin n → ℝ) (θ : ℝ) (tie : Bool) :
    |covariance (val f.eval) (val (halfspace w θ tie))| ≤
      3 * C * phi f.leaves * peak (halfspace w θ tie) :=
  unate_covariance h hc f (halfspace_unate w θ tie)

def Symmetric (F : Cube n → ℝ) : Prop := ∀ i j x, F (swap i j x) = F x

theorem symmetric_first {F : Cube n → ℝ} (hs : Symmetric F) (i j : Fin n) : first F i = first F j := by
  apply Fintype.expect_bijective _ (swap_inv i j).bijective
  intro x
  rw [hs, show swap i j x j = x i by simp [swap]]

theorem symmetric_pin {F : Cube n → ℝ} (hs : Symmetric F) (S : Finset (Fin n)) (x : Cube n)
    {i j : Fin n} (hi : i ∈ S) (hj : j ∈ S) : first (pin S x F) i = first (pin S x F) j := by
  apply Fintype.expect_bijective _ (swap_inv i j).bijective
  intro y
  simp only [pin, swap_pin S x y hi hj, hs i j, show swap i j y j = y i by simp [swap]]

def total (x : Cube n) : ℝ := ∑ i, sign (x i)

theorem total_sym : Symmetric (total (n := n)) := by
  intro i j x
  exact Equiv.sum_comp (Equiv.swap i j) (fun k => sign (x k))

theorem total_sq : (𝔼 x : Cube n, total x ^ 2) = (n : ℝ) := by
  have pair (i j : Fin n) : (𝔼 x : Cube n, sign (x i) * sign (x j)) = if i = j then 1 else 0 := by
    split
    · subst j; simp only [← sq, sign_sq, Fintype.expect_const]
    · next hij =>
        apply odd_mean _ i
        intro x
        rw [sign_flip, show flip i x j = x j by simp [flip, Ne.symm hij], neg_mul]
  simp only [total, sq, sum_mul, mul_sum, expect_sum_comm, pair]
  simp

theorem symmetric_peak {T : Cube n → Bool} (hs : Symmetric (val T)) :
    peak T ≤ 1 / Real.sqrt n := by
  apply peak_le (by positivity)
  intro i
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have e : (𝔼 x, val T x * total x) = (n : ℝ) * coeff T i := by
    simp only [total, mul_sum, expect_sum_comm]
    change (∑ j, first (val T) j) = _
    simp_rw [fun j => symmetric_first hs j i]
    simp [first, coeff, val]
  have b := expect_mul_sq_le_sq_mul_sq univ (val T) total
  rw [e, total_sq] at b
  simp only [val, sign_sq, Fintype.expect_const, one_mul] at b
  have r := Real.sqrt_pos.mpr hn
  have r2 := Real.sq_sqrt hn.le
  rw [le_div_iff₀ r]
  have sqb : (|coeff T i| * Real.sqrt n) ^ 2 ≤ (1 : ℝ)^2 := by
    rw [mul_pow, sq_abs, r2]
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [b]
  nlinarith [sq_nonneg (|coeff T i| * Real.sqrt n - 1)]

def threshold (θ : ℝ) (tie : Bool) (x : Cube n) : Bool := test θ tie (total x)

theorem symmetric_covariance (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    {T : Cube n → Bool} (hu : UnateOrdered T) (hs : Symmetric (val T)) :
    |covariance (val f.eval) (val T)| ≤ 3 * C * Real.sqrt (f.leaves / ((n : ℝ) * ell f.leaves)) := by
  refine (unate_covariance h hc f hu).trans ?_
  calc
    _ ≤ 3 * C * phi f.leaves * (1 / Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (symmetric_peak hs) (mul_nonneg (by positivity) (phi_nn _))
    _ = _ := by
      rw [div_mul_eq_div_div_swap, Real.sqrt_div (div_nonneg (by positivity) (ell_pos (by positivity)).le)]
      unfold phi ell
      ring

theorem threshold_covariance (h : LevelBound C) (hc : 0 < C) (f : Formula n)
    (θ : ℝ) (tie : Bool) : |covariance (val f.eval) (val (threshold θ tie))| ≤
      3 * C * Real.sqrt (f.leaves / ((n : ℝ) * ell f.leaves)) := by
  apply symmetric_covariance h hc f
  · have e : threshold (n := n) θ tie = halfspace (fun _ => 1) θ tie := by
      funext x; simp [threshold, total, halfspace, linear]
    rw [e]; exact halfspace_unate _ _ _
  · intro i j x; simp only [val, threshold, total_sym i j x]

end
end LevelOne.Cov
