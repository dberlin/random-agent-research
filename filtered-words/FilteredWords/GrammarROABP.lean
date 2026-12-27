module

public import FilteredWords.GrammarFPRAS

@[expose] public section

/-! # ROABP coefficients (note §1, last sentence of the example paragraph)

A read-once oblivious algebraic branching program in variables `X 0, …, X (n-1)` with layer `i`
the matrix `∑_{a ≤ D} X_i^a • Coef i a` (explicit coefficient lists) computes the matrix
polynomial `roabpPoly Coef = ∏ᵢ (∑ₐ X_i^a • Coef i a)` (ordered product). Its coefficient matrix at
the monomial `∏ X_i^{e i}` is the ordered product `∏ᵢ Coef i (e i)` (`roabpPoly_coeff`), and every
monomial with an exponent above `D` has coefficient zero (`roabpPoly_coeff_eq_zero`). Hence
`Zroabp` (letters = local powers, letter matrix = coefficient matrix) is the weighted number of
monomials whose coefficient matrix passes the linear test (`Zroabp_eq_coeff`); with
`ℓ` an entry after left and right multiplication these are the nonzero coefficients of the
polynomial computed by the ROABP. -/

set_option linter.unusedSectionVars false

namespace FilteredWords

open Finset

section Expand

/-- Ordered (noncommutative) expansion of a product of sums. -/
theorem prod_ofFn_sum {S A : Type*} [Semiring S] [Fintype A] :
    ∀ {n : ℕ} (M : Fin n → A → S),
      (List.ofFn fun i => ∑ a, M i a).prod = ∑ e : Fin n → A, (List.ofFn fun i => M i (e i)).prod
  | 0, M => by simp
  | n + 1, M => by
      rw [List.ofFn_succ, List.prod_cons, prod_ofFn_sum (fun i => M i.succ), Finset.sum_mul_sum]
      conv_rhs => rw [← (Fin.consEquiv fun _ => A).sum_comp, Fintype.sum_prod_type]
      simp [List.ofFn_succ, Fin.consEquiv]

/-- Scalars of a commutative ring pull out of an ordered product. -/
theorem prod_ofFn_smul {R S : Type*} [CommSemiring R] [Semiring S] [Algebra R S] :
    ∀ {n : ℕ} (r : Fin n → R) (B : Fin n → S),
      (List.ofFn fun i => r i • B i).prod = (∏ i, r i) • (List.ofFn B).prod
  | 0, r, B => by simp
  | n + 1, r, B => by
      rw [List.ofFn_succ, List.prod_cons, prod_ofFn_smul (fun i => r i.succ) (fun i => B i.succ),
        smul_mul_smul_comm, Fin.prod_univ_succ, List.ofFn_succ, List.prod_cons]

end Expand

variable {F : Type*} [Field F] {n d D : ℕ}

/-- Layer `i` of the ROABP: `∑_{a ≤ D} X_i^a • Coef i a`. -/
noncomputable def roabpLayer (Coef : Fin n → Fin (D + 1) → Matrix (Fin d) (Fin d) F) (i : Fin n) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) F) :=
  ∑ a : Fin (D + 1), ((MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (a : ℕ)) • (Coef i a).map MvPolynomial.C

/-- The matrix polynomial computed by the ROABP (ordered product of the layers). -/
noncomputable def roabpPoly (Coef : Fin n → Fin (D + 1) → Matrix (Fin d) (Fin d) F) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) F) :=
  (List.ofFn (roabpLayer Coef)).prod

/-- The exponent vector of a string of local powers. -/
noncomputable def expo (e : Fin n → Fin (D + 1)) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (e i : ℕ))

/-- The coefficient matrix of a matrix polynomial at a monomial. -/
noncomputable def coeffMat (f : Matrix (Fin d) (Fin d) (MvPolynomial (Fin n) F)) (m : Fin n →₀ ℕ) :
    Matrix (Fin d) (Fin d) F :=
  f.map (fun p => p.coeff m)

theorem expo_injective : Function.Injective (expo (n := n) (D := D)) := by
  intro e e' h
  funext i
  have := congrArg (fun f : Fin n →₀ ℕ => f i) h
  simp only [expo, Finsupp.coe_equivFunOnFinite_symm] at this
  exact Fin.ext this

theorem prod_X_pow_expo (e : Fin n → Fin (D + 1)) :
    ∏ i, (MvPolynomial.X i : MvPolynomial (Fin n) F) ^ (e i : ℕ) =
      MvPolynomial.monomial (expo e) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [expo]

/-- Expansion of the ROABP polynomial over coefficient strings. -/
theorem roabpPoly_eq (Coef : Fin n → Fin (D + 1) → Matrix (Fin d) (Fin d) F) :
    roabpPoly Coef = ∑ e : Fin n → Fin (D + 1), MvPolynomial.monomial (expo e) (1 : F) •
      ((List.ofFn fun i => Coef i (e i)).prod).map MvPolynomial.C := by
  unfold roabpPoly roabpLayer
  rw [prod_ofFn_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [prod_ofFn_smul, prod_X_pow_expo]
  congr 1
  have h := map_list_prod (MvPolynomial.C : F →+* MvPolynomial (Fin n) F).mapMatrix
    (List.ofFn fun i => Coef i (e i))
  rw [List.map_ofFn] at h
  exact h.symm

/-- **Coefficients of the ROABP polynomial**: the coefficient matrix at a monomial `m` is the sum
of the ordered products `∏ᵢ Coef i (e i)` over the coefficient strings `e` with exponent `m`. -/
theorem roabpPoly_coeffMat (Coef : Fin n → Fin (D + 1) → Matrix (Fin d) (Fin d) F)
    (m : Fin n →₀ ℕ) :
    coeffMat (roabpPoly Coef) m =
      ∑ e ∈ univ.filter (fun e : Fin n → Fin (D + 1) => expo e = m),
        (List.ofFn fun i => Coef i (e i)).prod := by
  ext a b
  rw [roabpPoly_eq, Finset.sum_filter]
  simp only [coeffMat, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [show (MvPolynomial.monomial (expo e) (1 : F)) *
      MvPolynomial.C ((List.ofFn fun i => Coef i (e i)).prod a b) =
      MvPolynomial.monomial (expo e) ((List.ofFn fun i => Coef i (e i)).prod a b) by
    rw [mul_comm, MvPolynomial.C_mul_monomial, mul_one]]
  rw [MvPolynomial.coeff_monomial]
  split_ifs <;> simp

/-- The coefficient matrix at the monomial of a coefficient string `e` is `∏ᵢ Coef i (e i)`. -/
theorem roabpPoly_coeff (Coef : Fin n → Fin (D + 1) → Matrix (Fin d) (Fin d) F)
    (e : Fin n → Fin (D + 1)) :
    coeffMat (roabpPoly Coef) (expo e) = (List.ofFn fun i => Coef i (e i)).prod := by
  rw [roabpPoly_coeffMat]
  have : univ.filter (fun e' : Fin n → Fin (D + 1) => expo e' = expo e) = {e} := by
    ext e'
    simp [expo_injective.eq_iff]
  rw [this, Finset.sum_singleton]

/-- Monomials not of the form `∏ X_i^{e i}` with all `e i ≤ D` have coefficient zero. -/
theorem roabpPoly_coeff_eq_zero (Coef : Fin n → Fin (D + 1) → Matrix (Fin d) (Fin d) F)
    (m : Fin n →₀ ℕ) (hm : ∀ e : Fin n → Fin (D + 1), expo e ≠ m) :
    coeffMat (roabpPoly Coef) m = 0 := by
  rw [roabpPoly_coeffMat]
  have : univ.filter (fun e : Fin n → Fin (D + 1) => expo e = m) = ∅ := by
    ext e
    simp [hm e]
  rw [this, Finset.sum_empty]

variable {W : Type*} [AddCommGroup W] [Module F W]

open Classical in
/-- **`Zroabp` counts the coefficients of the ROABP polynomial passing the test**: the total
weight of the exponent strings `e` whose coefficient matrix `C` in the polynomial computed by the
ROABP has `ℓ C ≠ 0`. (All other monomials have coefficient zero, `roabpPoly_coeff_eq_zero`.) -/
theorem Zroabp_eq_coeff (Coef : Fin n → Fin (D + 1) → Matrix (Fin d) (Fin d) F)
    (ℓ : Matrix (Fin d) (Fin d) F →ₗ[F] W) (wt : Fin n → Fin (D + 1) → ℝ) :
    Zroabp Coef ℓ wt = ∑ e ∈ univ.filter (fun e : Fin n → Fin (D + 1) =>
      ℓ (coeffMat (roabpPoly Coef) (expo e)) ≠ 0), ∏ i, wt i (e i) := by
  classical
  unfold Zroabp
  congr 1
  ext e
  simp [roabpPoly_coeff]

end FilteredWords
