module

public import MaryInterpolation
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} [∀ i, Fintype (A i)]
  (t : ∀ i, A i → ℝ) (ht : ∀ i, Function.Injective (t i)) (h : (∀ i, A i) → ℝ)

/-- Real polynomial agreement on the input nodes. -/
def Represents (P : MvPolynomial ι ℝ) : Prop :=
  ∀ x, MvPolynomial.eval (fun i => t i (x i)) P = h x

include ht in
/-- Reduction to the canonical box cannot introduce a monomial unless some
monomial of the original polynomial is coordinatewise at least as large. -/
lemma dominating_monomial {P : MvPolynomial ι ℝ} (hP : Represents t h P)
    {μ : Exponent A} (hc : coeff t h μ ≠ 0) :
    ∃ d ∈ P.support, ∀ i, (μ i).val ≤ d i := by
  have he : coeff t h μ = ∑ d ∈ P.support, P.coeff d *
      ∏ i, ∑ a, dual (t i) (μ i).val a * t i a ^ d i := by
    unfold coeff
    unfold Represents at hP
    simp_rw [← hP, MvPolynomial.eval_eq', sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [Fintype.prod_sum, mul_sum]
    apply sum_congr rfl
    intro x _
    rw [prod_mul_distrib, mul_assoc, mul_comm (∏ i, t i (x i) ^ d i)]
  rw [he] at hc
  obtain ⟨d, hd, hd'⟩ := exists_ne_zero_of_sum_ne_zero hc
  refine ⟨d, hd, fun i => ?_⟩
  by_contra! hlt
  have hn := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hd').2 i (mem_univ i)
  have hz := dual_pow (t i) (ht i) (μ i).val ⟨d i, hlt.trans (μ i).isLt⟩
  exact hn (hz.trans (ite_eq_right hlt.ne'))

include ht in
lemma degree_minimal {P : MvPolynomial ι ℝ} (hP : Represents t h P) :
    degree t h ≤ P.totalDegree := by
  apply Finset.sup_le
  intro μ hμ
  obtain ⟨d, hd, hdom⟩ := dominating_monomial t ht h hP (mem_filter.mp hμ).2
  have he := MvPolynomial.le_totalDegree hd
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at he
  exact (sum_le_sum fun i _ => hdom i).trans he

/-- The bounded coefficient array viewed as a Mathlib multivariate polynomial. -/
def canonical : MvPolynomial ι ℝ :=
  ∑ μ : Exponent A, MvPolynomial.C (coeff t h μ) * ∏ i, MvPolynomial.X i ^ (μ i).val

include ht in
lemma canonical_represents : Represents t h (canonical t h) := by
  intro x
  simpa only [canonical, map_sum, map_mul, map_prod, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, evaluate] using evaluate_coeff t ht h x

include ht in
lemma canonical_totalDegree : (canonical t h).totalDegree = degree t h := by
  refine le_antisymm ?_ (degree_minimal t ht h (canonical_represents t ht h))
  apply MvPolynomial.totalDegree_finsetSum_le
  intro μ _
  by_cases hm : coeff t h μ = 0
  · simp [hm]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  simp only [MvPolynomial.totalDegree_X_pow]
  exact le_sup (f := fun ν : Exponent A => ∑ i, (ν i).val) (mem_filter.mpr ⟨mem_univ _, hm⟩)

include ht in
/-- Definition 1 also equals the minimum degree among unrestricted polynomials. -/
theorem degree_isLeast : IsLeast {d | ∃ P, Represents t h P ∧ P.totalDegree = d} (degree t h) := by
  refine ⟨⟨canonical t h, canonical_represents t ht h, canonical_totalDegree t ht h⟩, ?_⟩
  rintro d ⟨P, hp, rfl⟩
  exact degree_minimal t ht h hp

end MarySensitivity
