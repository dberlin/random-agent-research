module

public import Mathlib

@[expose] public section

/-!
# Separated polynomials, test minors and the cut lemma

For a set `S` of variables, `Sep S g w` says that `g` is a sum of at most `w` products of a
polynomial in the variables of `S` and a polynomial in the other variables (Lemma 4(a) of the
paper identifies the least such `w` with the coefficient rank across `S | Sᶜ`).

A *test minor* is a square submatrix of the coefficient matrix of `g`, with rows indexed by
monomials in the variables of `S` and columns by monomials in the other variables, whose
determinant is nonzero.  `Sep.card_le_of_testMinor` says that a test minor with `N` rows forces
`N ≤ w`, over any field.

An ROABP of width `w` reads the variables in the order `H.order : Fin n ≃ σ`; its `k`-th factor
is a `w × w` matrix of univariate polynomials in the `k`-th variable read.  Smaller layer widths
are covered by padding with zeros.  `Roabp.sep_cut` is the cut lemma (Lemma 5 of the paper,
with `y₀ = 0` and `α`, `β` the identity).
-/

namespace DetOrbit

open MvPolynomial Matrix

variable {K : Type*} [Field K] {σ : Type*}

/-- `g` is a sum of at most `w` products of a polynomial in the variables of `S` and a polynomial
in the variables outside `S`. -/
def Sep (S : Set σ) (g : MvPolynomial σ K) (w : ℕ) : Prop :=
  ∃ l m : Fin w → MvPolynomial σ K, (∀ i, l i ∈ supported K S) ∧
    (∀ i, m i ∈ supported K Sᶜ) ∧ g = ∑ i, l i * m i

lemma support_subset_of_mem_supported {S : Set σ} {p : MvPolynomial σ K}
    (hp : p ∈ supported K S) {a : σ →₀ ℕ} (ha : p.coeff a ≠ 0) : ↑a.support ⊆ S := by
  classical
  intro i hi
  apply (mem_supported.mp hp)
  simp only [Finset.mem_coe]
  exact (mem_vars_iff_mem_support i).mpr ⟨a, mem_support_iff.mpr ha, hi⟩

/-- The coefficient of a separated monomial in a separated product. -/
lemma coeff_add_mul_of_supported {S : Set σ} {p q : MvPolynomial σ K}
    (hp : p ∈ supported K S) (hq : q ∈ supported K Sᶜ) {μ ν : σ →₀ ℕ}
    (hμ : ↑μ.support ⊆ S) (hν : ↑ν.support ⊆ Sᶜ) :
    (p * q).coeff (μ + ν) = p.coeff μ * q.coeff ν := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (μ, ν) ?_ ?_
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    by_contra hcon
    have ha : p.coeff a ≠ 0 := left_ne_zero_of_mul hcon
    have hb : q.coeff b ≠ 0 := right_ne_zero_of_mul hcon
    have hsa := support_subset_of_mem_supported hp ha
    have hsb := support_subset_of_mem_supported hq hb
    apply hne
    have key : ∀ x, a x = μ x ∧ b x = ν x := by
      intro x
      have hx := congrArg (fun f => f x) hab
      simp only [Finsupp.add_apply] at hx
      by_cases hxS : x ∈ S
      · have h1 : b x = 0 := by
          by_contra h
          exact hsb (Finsupp.mem_support_iff.mpr h) hxS
        have h2 : ν x = 0 := by
          by_contra h
          exact hν (Finsupp.mem_support_iff.mpr h) hxS
        omega
      · have h1 : a x = 0 := by
          by_contra h
          exact hxS (hsa (Finsupp.mem_support_iff.mpr h))
        have h2 : μ x = 0 := by
          by_contra h
          exact hxS (hμ (Finsupp.mem_support_iff.mpr h))
        omega
    ext x
    · exact (key x).1
    · exact (key x).2
  · intro h
    simp [Finset.HasAntidiagonal.mem_antidiagonal] at h

/-- **Test minors.**  Over any field, if `g` is a sum of `w` separated products across `S | Sᶜ`
and the coefficient matrix of `g` has a nonsingular square submatrix with rows indexed by
monomials `μ i` in the variables of `S` and columns indexed by monomials `ν j` in the other
variables, then the size of the submatrix is at most `w`. -/
theorem Sep.card_le_of_testMinor {S : Set σ} {g : MvPolynomial σ K} {w : ℕ} (h : Sep S g w)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ ν : ι → σ →₀ ℕ)
    (hμ : ∀ i, ↑(μ i).support ⊆ S) (hν : ∀ j, ↑(ν j).support ⊆ Sᶜ)
    (hdet : (Matrix.of fun i j => g.coeff (μ i + ν j)).det ≠ 0) : Fintype.card ι ≤ w := by
  classical
  obtain ⟨l, m, hl, hm, rfl⟩ := h
  set Lm : Matrix ι (Fin w) K := Matrix.of fun i k => (l k).coeff (μ i)
  set Rm : Matrix (Fin w) ι K := Matrix.of fun k j => (m k).coeff (ν j)
  have hfac : (Matrix.of fun i j => (∑ k, l k * m k).coeff (μ i + ν j)) = Lm * Rm := by
    ext i j
    simp only [Matrix.of_apply, coeff_sum, Matrix.mul_apply, Lm, Rm]
    exact Finset.sum_congr rfl fun k _ => coeff_add_mul_of_supported (hl k) (hm k) (hμ i) (hν j)
  rw [hfac] at hdet
  have hunit : IsUnit (Lm * Rm) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  have h1 := Matrix.rank_of_isUnit _ hunit
  have h2 := Matrix.rank_mul_le_left Lm Rm
  have h3 := Matrix.rank_le_card_width Lm
  simp only [Fintype.card_fin] at h3
  omega

/-- A read-once oblivious algebraic branching program of width `w` on the variables `σ`, reading
`H.order 0, H.order 1, …`. -/
structure Roabp (K : Type*) [Field K] (σ : Type*) (n w : ℕ) where
  /-- The variable read at each step. -/
  order : Fin n ≃ σ
  /-- The start vector. -/
  u : Fin w → K
  /-- The end vector. -/
  v : Fin w → K
  /-- The factors: univariate polynomial matrices. -/
  M : Fin n → Matrix (Fin w) (Fin w) (Polynomial K)

namespace Roabp

variable {n w : ℕ}

/-- The `k`-th factor, evaluated at the variable read at step `k`. -/
noncomputable def factor (H : Roabp K σ n w) (k : Fin n) : Matrix (Fin w) (Fin w) (MvPolynomial σ K) :=
  (H.M k).map (Polynomial.aeval (X (H.order k)))

/-- The polynomial computed by `H`: `u · M₀(y_{π 0}) ⋯ M_{n-1}(y_{π (n-1)}) · v`. -/
noncomputable def eval (H : Roabp K σ n w) : MvPolynomial σ K :=
  (fun i => C (H.u i)) ⬝ᵥ ((List.ofFn H.factor).prod *ᵥ fun j => C (H.v j))

/-- Products of matrices with entries in a subalgebra have entries in the subalgebra. -/
lemma prod_mem {A : Subalgebra K (MvPolynomial σ K)} :
    ∀ (L : List (Matrix (Fin w) (Fin w) (MvPolynomial σ K))), (∀ N ∈ L, ∀ i j, N i j ∈ A) →
      ∀ i j, L.prod i j ∈ A
  | [], _, i, j => by
    simp only [List.prod_nil, Matrix.one_apply]
    split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  | N :: L, h, i, j => by
    simp only [List.prod_cons, Matrix.mul_apply]
    exact A.sum_mem fun k _ => A.mul_mem (h N (by simp) i k)
      (prod_mem L (fun N' hN' => h N' (by simp [hN'])) k j)

lemma factor_mem (H : Roabp K σ n w) (k : Fin n) {S : Set σ} (hk : H.order k ∈ S) (i j : Fin w) :
    H.factor k i j ∈ supported K S := by
  simp only [factor, Matrix.map_apply]
  have : ∀ p : Polynomial K, Polynomial.aeval (X (H.order k) : MvPolynomial σ K) p ∈
      supported K S := by
    intro p
    induction p using Polynomial.induction_on with
    | C a => simpa using (supported K S).algebraMap_mem a
    | add p q hp hq => simpa using (supported K S).add_mem hp hq
    | monomial m a _ =>
      simpa [pow_succ] using (supported K S).mul_mem ((supported K S).algebraMap_mem a)
        ((supported K S).pow_mem (X_mem_supported.mpr hk) (m + 1))
  exact this _

/-- **Cut lemma.**  For every `m`, an ROABP of width `w` computes a sum of at most `w` products
of a polynomial in the first `m` variables read and a polynomial in the others. -/
theorem sep_cut (H : Roabp K σ n w) (m : ℕ) :
    Sep (H.order '' {k | k.val < m}) H.eval w := by
  classical
  set S := H.order '' {k | k.val < m}
  set L := List.ofFn H.factor
  set P := (L.take m).prod
  set Q := (L.drop m).prod
  have hP : ∀ i j, P i j ∈ supported K S := by
    refine prod_mem _ ?_
    intro N hN i j
    obtain ⟨t, ht, rfl⟩ := List.mem_take_iff_getElem.mp hN
    have htn : t < n := by simpa [L] using lt_of_lt_of_le ht (min_le_right _ _)
    simp only [L, List.getElem_ofFn]
    exact factor_mem H ⟨t, htn⟩ (S := S) ⟨⟨t, htn⟩, lt_of_lt_of_le ht (min_le_left _ _), rfl⟩ i j
  have hQ : ∀ i j, Q i j ∈ supported K Sᶜ := by
    refine prod_mem _ ?_
    intro N hN i j
    obtain ⟨t, ht, rfl⟩ := List.mem_drop_iff_getElem.mp hN
    have htn : m + t < n := by simpa [L, add_comm] using ht
    simp only [L, List.getElem_ofFn]
    refine factor_mem H ⟨m + t, htn⟩ (S := Sᶜ) ?_ i j
    rintro ⟨k, hk, hk'⟩
    have := H.order.injective hk'
    rw [this] at hk
    simp at hk
  have hsplit : L.prod = P * Q := by
    rw [← List.prod_append, List.take_append_drop]
  refine ⟨fun k => ((fun i => C (H.u i)) ᵥ* P) k, fun k => (Q *ᵥ fun j => C (H.v j)) k,
    ?_, ?_, ?_⟩
  · intro k
    simp only [vecMul, dotProduct]
    exact Subalgebra.sum_mem _ fun i _ =>
      Subalgebra.mul_mem _ (by simpa using (supported K S).algebraMap_mem (H.u i)) (hP i k)
  · intro k
    simp only [mulVec, dotProduct]
    exact Subalgebra.sum_mem _ fun j _ =>
      Subalgebra.mul_mem _ (hQ k j) (by simpa using (supported K Sᶜ).algebraMap_mem (H.v j))
  · have : H.eval = (fun i => C (H.u i)) ⬝ᵥ ((P * Q) *ᵥ fun j => C (H.v j)) := by
      rw [← hsplit]; rfl
    rw [this, ← mulVec_mulVec, dotProduct_mulVec]
    rfl

/-- **Width lower bound from a test minor across a cut.**  If the polynomial computed by an
ROABP of width `w` has a test minor with `N` rows across the cut after the first `m` variables
read, then `N ≤ w`. -/
theorem card_le_width_of_testMinor (H : Roabp K σ n w) (m : ℕ)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (μ ν : ι → σ →₀ ℕ)
    (hμ : ∀ i, ↑(μ i).support ⊆ H.order '' {k | k.val < m})
    (hν : ∀ j, ↑(ν j).support ⊆ (H.order '' {k | k.val < m})ᶜ)
    (hdet : (Matrix.of fun i j => H.eval.coeff (μ i + ν j)).det ≠ 0) : Fintype.card ι ≤ w :=
  (H.sep_cut m).card_le_of_testMinor μ ν hμ hν hdet

end Roabp

end DetOrbit
