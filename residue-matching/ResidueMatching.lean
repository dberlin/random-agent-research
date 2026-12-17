import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite correction lemmas for exact residue matching. The frequency and
sample spaces are arbitrary finite types. The analytic estimates on the
Fourier columns are inputs to the linear algebra, not additional axioms. -/
namespace ResidueMatching
open Finset

/-- Adding a reduced p-power shift to a frequency of denominator coprime
to p leaves the full product as reduced denominator. Use e = 1 or 2. -/
theorem shift_reduced {a d j p : ℕ} (e : ℕ) (prime : Nat.Prime p)
    (reduced : a.Coprime d) (missing : ¬p ∣ d) (unit : ¬p ∣ j) :
    (a * p^e + j * d).Coprime (d * p^e) := by
  have hd := (prime.coprime_iff_not_dvd.mpr missing).pow_left e
  have hj := (prime.coprime_iff_not_dvd.mpr unit).pow_left e
  apply Nat.Coprime.mul_right
  · rw [Nat.coprime_add_mul_right_left]
    exact reduced.mul_left hd
  · rw [add_comm, Nat.coprime_add_mul_right_left]
    exact hj.symm.mul_left hd.symm

variable {I : Type} [Fintype I]

noncomputable def mass (w : I → ℝ) (u : I → ℂ) : ℝ := ∑ i, w i * ‖u i‖

private theorem mass_pos (w : I → ℝ) (hw : ∀ i, 1 ≤ w i) (u : I → ℂ)
    (hu : u ≠ 0) : 0 < mass w u := by
  obtain ⟨j, hj⟩ : ∃ j, u j ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  exact sum_pos' (fun i _ => mul_nonneg (zero_le_one.trans (hw i)) (norm_nonneg _))
    ⟨j, mem_univ _, mul_pos (zero_lt_one.trans_le (hw j)) (norm_pos_iff.mpr hj)⟩

/-- A column bound on the error matrix gives a uniform lower bound on
its perturbation of the identity, in the weighted sum norm. -/
theorem column_bound (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (M : (I → ℂ) →ₗ[ℂ] (I → ℂ)) (E : I → I → ℂ)
    (repr : ∀ u i, M u i - u i = ∑ j, E i j * u j)
    (col : ∀ j, ∑ i, w i * ‖E i j‖ ≤ w j / 2) (u : I → ℂ) :
    mass w u ≤ 2 * mass w (M u) := by
  have err : (∑ i, w i * ‖M u i - u i‖) ≤ mass w u / 2 := by
    calc
      _ ≤ ∑ i, ∑ j, w i * ‖E i j‖ * ‖u j‖ := by
        apply sum_le_sum
        intro i _
        rw [repr]
        have h := mul_le_mul_of_nonneg_left (norm_sum_le univ (fun j => E i j * u j))
          (zero_le_one.trans (hw i))
        simpa only [norm_mul, mul_sum, mul_assoc] using h
      _ = ∑ j, (∑ i, w i * ‖E i j‖) * ‖u j‖ := by
        rw [sum_comm]; simp only [sum_mul]
      _ ≤ ∑ j, w j / 2 * ‖u j‖ := sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (col j) (norm_nonneg _))
      _ = _ := by
        unfold mass
        simp only [div_eq_mul_inv, sum_mul]
        exact sum_congr rfl (fun _ _ => by ring)
  have tri : mass w u ≤ mass w (M u) + ∑ i, w i * ‖M u i - u i‖ := by
    unfold mass
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro i _
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (hw i))
    simpa using norm_sub_le (M u i) (M u i - u i)
  linarith

/-- Existence and size of the exact correction, without any realness
assumption on the individual columns or on the residual. -/
theorem solve (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (M : (I → ℂ) →ₗ[ℂ] (I → ℂ)) (E : I → I → ℂ)
    (repr : ∀ u i, M u i - u i = ∑ j, E i j * u j)
    (col : ∀ j, ∑ i, w i * ‖E i j‖ ≤ w j / 2) (v : I → ℂ) :
    ∃ u, M u = v ∧ mass w u ≤ 2 * mass w v := by
  have bound := column_bound w hw M E repr col
  have inj : Function.Injective M := by
    intro a b hab
    by_contra h
    have pos := mass_pos w hw (a - b) (sub_ne_zero.mpr h)
    have le := bound (a - b)
    rw [map_sub, hab, sub_self] at le
    have zero : mass w 0 = 0 := by simp [mass]
    rw [zero, mul_zero] at le
    exact pos.not_ge le
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp inj v
  exact ⟨u, hu, hu ▸ bound u⟩

/-- The absolute correction at one sample point, from a bound on its
column values. Taking real parts cannot increase this cost. -/
theorem correction_bound (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (u f : I → ℂ) (R : ℝ) (hr : 0 ≤ R) (hf : ∀ i, ‖f i‖ ≤ R) :
    |(∑ i, u i * f i).re| ≤ R * mass w u := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [norm_mul, mul_comm ‖u i‖]
  exact mul_le_mul (hf i) (le_mul_of_one_le_left (norm_nonneg _) (hw i)) (norm_nonneg _) hr

/-- Nonnegativity and the cost of the reserve at a sample point. -/
theorem reserve (w B H C : ℝ) (hw : 0 ≤ w) (hb : B ≤ 1) (hh : 0 ≤ H)
    (hc : |C| ≤ B) :
    0 ≤ w * (B + (1 - B) * H + C) ∧
      w * (B + (1 - B) * H + C) ≤ w * (H + 2 * B) := by
  obtain ⟨lo, hi⟩ := abs_le.mp hc
  have nn := (abs_nonneg C).trans hc
  constructor
  · exact mul_nonneg hw (by linarith [mul_nonneg (sub_nonneg.mpr hb) hh])
  · exact mul_le_mul_of_nonneg_left (by linarith [mul_nonneg nn hh]) hw

omit [Fintype I] in
/-- A real part preserves the complex moments of a real target when the
test family is closed under conjugation. Uniform counting units are used. -/
theorem real_moments {X : Type} [Fintype X] (χ : I → X → ℂ) (g : X → ℂ)
    (closed : ∀ i, ∃ j, ∀ x, χ j x = star (χ i x))
    (eqn : ∀ i, ∑ x, χ i x * g x = ∑ x, χ i x) (i : I) :
    ∑ x, χ i x * ((g x).re : ℂ) = ∑ x, χ i x := by
  obtain ⟨j, hj⟩ := closed i
  have other : ∑ x, χ i x * star (g x) = ∑ x, χ i x := by
    have h := congrArg (fun z : ℂ => star z) (eqn j)
    simpa only [star_sum, star_mul, hj, star_star, mul_comm] using h
  have htwo (z : ℂ) : 2 * (z.re : ℂ) = z + star z := by
    apply Complex.ext <;> simp [two_mul]
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  calc
    _ = ∑ x, χ i x * (2 * ((g x).re : ℂ)) := by
      rw [mul_sum]
      exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
    _ = _ := by
      simp_rw [htwo, mul_add]
      rw [sum_add_distrib, eqn i, other, two_mul]

/-- Given the residual identity and column budget, solve once and obtain
a real nonnegative density with all required moments, preserving the
specified base density at every point outside the correcting support. -/
theorem exact_correction {X : Type} [Fintype X]
    (w : I → ℝ) (hw : ∀ i, 1 ≤ w i)
    (M : (I → ℂ) →ₗ[ℂ] (I → ℂ)) (E : I → I → ℂ)
    (repr : ∀ u i, M u i - u i = ∑ j, E i j * u j)
    (col : ∀ j, ∑ i, w i * ‖E i j‖ ≤ w j / 2)
    (χ : I → X → ℂ) (closed : ∀ i, ∃ j, ∀ x, χ j x = star (χ i x))
    (base : X → ℝ)
    (f : X → I → ℂ) (v : I → ℂ)
    (residual : ∀ i, v i = (∑ x, χ i x) - ∑ x, χ i x * (base x : ℂ))
    (response : ∀ u i, M u i = ∑ x, χ i x * (∑ j, u j * f x j))
    (R : X → ℝ) (nonneg : ∀ x, 0 ≤ R x) (bound : ∀ x i, ‖f x i‖ ≤ R x)
    (margin : ∀ x, R x * (2 * mass w v) ≤ base x) :
    ∃ ν : X → ℝ, (∀ x, 0 ≤ ν x ∧ ν x ≤ 2 * base x) ∧
      (∀ x, (∀ i, f x i = 0) → ν x = base x) ∧
      ∀ i, ∑ x, χ i x * (ν x : ℂ) = ∑ x, χ i x := by
  obtain ⟨u, hu, hsize⟩ := solve w hw M E repr col v
  let g : X → ℂ := fun x => (base x : ℂ) + ∑ i, u i * f x i
  refine ⟨fun x => (g x).re, ?_, ?_, real_moments χ g closed ?_⟩
  · intro x
    have h := (correction_bound w hw u (f x) (R x) (nonneg x) (bound x)).trans
      ((mul_le_mul_of_nonneg_left hsize (nonneg x)).trans (margin x))
    simp only [g, Complex.add_re, Complex.ofReal_re]
    obtain ⟨lo, hi⟩ := abs_le.mp h
    constructor <;> linarith
  · intro x hx
    simp [g, hx]
  · intro i
    simp only [g, mul_add, sum_add_distrib]
    rw [← response u i, hu, residual i, add_sub_cancel]

/-- Given equality of moments for a signed test, its uniform sum is at
most minus the prescribed mass. No bound is used on the forbidden set. -/
theorem signed_test {X : Type} [Fintype X] [DecidableEq X]
    (Y D : Finset X) (K ν : X → ℝ) (positive : ∀ x, 0 ≤ ν x)
    (vanish : ∀ x ∈ D, ν x = 0) (yes : ∀ x ∈ Y, K x ≤ -1)
    (gap : ∀ x ∉ Y, x ∉ D → K x ≤ 0)
    (matched : ∑ x, K x = ∑ x, ν x * K x) :
    ∑ x, K x ≤ -(∑ x ∈ Y, ν x) := by
  rw [matched]
  calc
    _ ≤ ∑ x, if x ∈ Y then -ν x else 0 := by
      apply sum_le_sum
      intro x _
      by_cases y : x ∈ Y
      · simp only [y, ite_true]
        simpa using mul_le_mul_of_nonneg_left (yes x y) (positive x)
      simp only [y, ite_false]
      by_cases d : x ∈ D
      · simp [vanish x d]
      exact mul_nonpos_of_nonneg_of_nonpos (positive x) (gap x y d)
    _ = _ := by simp [sum_ite_mem]

#print axioms shift_reduced
#print axioms column_bound
#print axioms solve
#print axioms correction_bound
#print axioms reserve
#print axioms real_moments
#print axioms exact_correction
#print axioms signed_test
end ResidueMatching
