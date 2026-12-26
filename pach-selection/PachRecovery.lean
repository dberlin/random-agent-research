module

public import PachIteration

@[expose] public section

namespace PachSelection

noncomputable section
open Finset MvPolynomial Matrix Equiv
open scoped Matrix

variable {d : ℕ}

/-- The pencil after the two variables in each group have been identified. -/
def momentPencil (A : Fin d → Matrix (Fin d) (Fin d) ℝ) : MvPolynomial (Fin d) ℝ :=
  (Matrix.of fun i j => ∑ a, C (A a i j) * X a).det

theorem momentPencil_eval (A : Fin d → Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    eval z (momentPencil A) = (∑ i, z i • A i).det := by
  rw [momentPencil, RingHom.map_det]
  congr 1
  ext i j
  simp [Matrix.sum_apply, mul_comm]

private theorem hits_once (f : Fin d → Fin d) :
    (∑ i, Finsupp.single (f i) 1 : Fin d →₀ ℕ) = groupedExponent d ↔
      Function.Bijective f := by
  constructor
  · intro h
    rw [← Finite.surjective_iff_bijective]
    intro j
    by_contra hj
    push Not at hj
    have he := DFunLike.congr_fun h j
    simp [Finsupp.finsetSum_apply, hj, groupedExponent] at he
  · intro h
    refine ((Equiv.ofBijective f h).sum_comp (fun j => Finsupp.single j (1 : ℕ))).trans ?_
    ext j
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, groupedExponent]

private theorem full_linear_product (a : Fin d → Fin d → ℝ) :
    (∏ i, ∑ j, C (a i j) * X j).coeff (groupedExponent d) =
      ∑ τ : Perm (Fin d), ∏ i, a i (τ i) := by
  classical
  simp only [prod_univ_sum, Fintype.piFinset_univ, coeff_sum, C_mul_X_eq_monomial,
    ← monomial_sum_prod, coeff_monomial]
  simp_rw [hits_once]
  rw [← sum_filter]
  exact sum_bij (fun p h => Equiv.ofBijective p (mem_filter.mp h).2) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => by injection h)
    (fun b _ => ⟨b, mem_filter.mpr ⟨mem_univ _, b.bijective⟩, Equiv.coe_fn_injective rfl⟩)
    (fun _ _ => rfl)

private theorem moment_expansion (A : Fin d → Matrix (Fin d) (Fin d) ℝ) :
    (momentPencil A).coeff (groupedExponent d) =
      ∑ σ : Perm (Fin d), ((Perm.sign σ : ℤ) : ℝ) *
        ∑ τ : Perm (Fin d), ∏ i, A (τ i) (σ i) i := by
  rw [momentPencil, det_apply', coeff_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← map_intCast (C : ℝ →+* MvPolynomial (Fin d) ℝ), coeff_C_mul]
  exact congrArg _ (full_linear_product (fun i j => A j (σ i) i))

/-- With just one rank-one matrix per colour the pencil is the determinant of
`Vᵀ diag(z) V`; no factorial occurs in the squarefree coefficient. -/
theorem momentPencil_rankOne (V : Matrix (Fin d) (Fin d) ℝ) :
    (momentPencil (fun i => vecMulVec (V i) (V i))).coeff (groupedExponent d) = V.det ^ 2 := by
  have he : momentPencil (fun i => vecMulVec (V i) (V i)) =
      C (V.det ^ 2) * ∏ i : Fin d, X i := by
    apply MvPolynomial.funext
    intro z
    rw [momentPencil_eval]
    have hm : ∑ i, z i • vecMulVec (V i) (V i) = Vᵀ * diagonal z * V := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
        Matrix.mul_diagonal, Matrix.transpose_apply]
      exact sum_congr rfl fun _ _ => by ring
    rw [hm, det_mul, det_mul, det_transpose, det_diagonal]
    simp only [map_mul, eval_C, map_prod, eval_X]
    ring
  have hx : (∏ i : Fin d, X i : MvPolynomial (Fin d) ℝ) = monomial (groupedExponent d) 1 := by
    have h := (hits_once (d := d) id).mpr Function.bijective_id
    rw [← h, monomial_sum_one]
    rfl
  rw [he, coeff_C_mul, hx, coeff_monomial, ite_eq_left rfl, mul_one]

variable {ι : Fin d → Type*} [∀ i, Fintype (ι i)]

/-- Unnormalized second moments, allowing a different finite law in each colour. -/
def rowMoment (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ) (i : Fin d) :=
  ∑ a, w i a • vecMulVec (v i a) (v i a)

private theorem rowMoment_product (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (σ τ : Perm (Fin d)) :
    (∏ i, rowMoment w v (τ i) (σ i) i) =
      ∑ a : ∀ i, ι i, (∏ i, w i (a i)) *
        ∏ i, vecMulVec (v (τ i) (a (τ i))) (v (τ i) (a (τ i))) (σ i) i := by
  classical
  have reindex : (∏ i, rowMoment w v (τ i) (σ i) i) =
      ∏ j, rowMoment w v j (σ (τ.symm j)) (τ.symm j) :=
    Fintype.prod_equiv τ _ _ (fun i => by simp)
  rw [reindex]
  simp only [rowMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    prod_univ_sum, Fintype.piFinset_univ, prod_mul_distrib]
  refine sum_congr rfl fun a _ => congrArg ((∏ i, w i (a i)) * ·) ?_
  symm
  exact Fintype.prod_equiv τ _ _ (fun i => by simp)

/-- The squarefree coefficient is the integral of the squared determinant over
independent choices. Neither normalization nor nonsingularity is needed. -/
theorem momentPencil_coefficient (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ) :
    (momentPencil (rowMoment w v)).coeff (groupedExponent d) =
      ∑ a : ∀ i, ι i, (∏ i, w i (a i)) * (Matrix.of fun i => v i (a i)).det ^ 2 := by
  rw [moment_expansion]
  simp_rw [← momentPencil_rankOne, moment_expansion, rowMoment_product]
  simp only [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun τ _ => ?_
  exact mul_left_comm _ _ _

/-- Recover the determinant bound with the actual mass loss from the perturbed
capacity estimate. The determinant bound is only required on positive-weight tuples. -/
theorem grouped_moment_recovery (p : GroupedPolynomial d) (hs : GroupedSlices p)
    (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (hdiag : ∀ z, groupedEval p z z = (∑ i, z i • rowMoment w v i).det)
    {q L M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hmass : ∀ i, ∑ a, w i a ≤ 1 + 2*q)
    (hM : ∀ a : ∀ i, ι i, (∀ i, 0 < w i (a i)) → |(Matrix.of fun i => v i (a i)).det| ≤ M)
    (hcap : ∀ z, (∀ i, 0 < z i) → L * (∏ i, z i) ≤ groupedEval p z (fun i => q * z i)) :
    Real.exp (-(q * d)) * L ≤ (1 + 2*q)^d * M^2 := by
  classical
  have h := grouped_coefficient_lower_bound hs hq hq₁ hcap
  have he : groupedDiagonal p = momentPencil (rowMoment w v) := by
    apply MvPolynomial.funext
    intro z
    rw [groupedDiagonal_eval, hdiag, momentPencil_eval]
  rw [he, momentPencil_coefficient] at h
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (∏ i, ∑ a, w i a) ≤ (1 + 2*q)^d from ?_) (sq_nonneg M)))
  · rw [prod_univ_sum, Fintype.piFinset_univ, sum_mul]
    refine sum_le_sum fun a _ => ?_
    by_cases ha : ∀ i, 0 < w i (a i)
    · exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((hM a ha).trans (le_abs_self _)))
        (prod_nonneg fun i _ => hw i _)
    push Not at ha
    obtain ⟨i,hi⟩ := ha
    rw [prod_eq_zero (mem_univ i) (hi.antisymm (hw i _)), zero_mul, zero_mul]
  · simpa using prod_le_prod₀ (s := univ) (fun i _ => sum_nonneg fun a _ => hw i a)
      (fun i _ => hmass i)

/-- The paired determinant before identification, with a distinguished row `y i`
and a second-moment perturbation `G i` for every colour. -/
def pairedDet (y : Fin d → Fin d → ℝ) (G : Fin d → Matrix (Fin d) (Fin d) ℝ) :
    GroupedPolynomial d :=
  (Matrix.of fun j k => ∑ i, (X (Sum.inl i) * C (y i j * y i k) +
    X (Sum.inr i) * C (G i j k))).det

theorem pairedDet_eval (y : Fin d → Fin d → ℝ) (G : Fin d → Matrix (Fin d) (Fin d) ℝ)
    (u t : Fin d → ℝ) :
    groupedEval (pairedDet y G) u t =
      (∑ i, (u i • vecMulVec (y i) (y i) + t i • G i)).det := by
  rw [groupedEval, pairedDet, RingHom.map_det]
  congr 1
  ext j k
  simp [Matrix.sum_apply, vecMulVec_apply]

/-- The mass-one distinguished row is added to the perturbation law, not sampled
in place of it. Zero-weight atoms need not lie in the prescribed hull. -/
theorem pairedDet_recovery (y : Fin d → Fin d → ℝ)
    (w : ∀ i, ι i → ℝ) (v : ∀ i, ι i → Fin d → ℝ)
    (K : Fin d → Set (Fin d → ℝ)) (hy : ∀ i, y i ∈ K i)
    (hw : ∀ i a, 0 ≤ w i a) (hv : ∀ i a, 0 < w i a → v i a ∈ K i)
    {q L M : ℝ} (hq : 0 < q) (hq₁ : q ≤ 1)
    (hmass : ∀ i, ∑ a, w i a ≤ 2*q)
    (hM : ∀ Y : Matrix (Fin d) (Fin d) ℝ, (∀ i, Y i ∈ K i) → |Y.det| ≤ M)
    (hs : GroupedSlices (pairedDet y (rowMoment w v)))
    (hcap : ∀ z : Fin d → ℝ, (∀ i, 0 < z i) → L * (∏ i, z i) ≤
      (∑ i, z i • (vecMulVec (y i) (y i) + q • rowMoment w v i)).det) :
    Real.exp (-(q * d)) * L ≤ (1 + 2*q)^d * M^2 := by
  let mass : ∀ i, Option (ι i) → ℝ := fun i a => Option.elim a 1 (w i)
  let row : ∀ i, Option (ι i) → Fin d → ℝ := fun i a => Option.elim a (y i) (v i)
  refine grouped_moment_recovery _ hs mass row ?_ ?_ hq hq₁ ?_ ?_ ?_
  · intro i a
    cases a with
    | none => exact zero_le_one
    | some a => exact hw i a
  · intro z
    rw [pairedDet_eval]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp [rowMoment, Fintype.sum_option, mass, row, smul_add]
  · intro i
    simpa [Fintype.sum_option, mass] using add_le_add_right (hmass i) (1 : ℝ)
  · intro a ha
    apply hM
    intro i
    change row i (a i) ∈ K i
    have hi := ha i
    cases h : a i with
    | none => exact hy i
    | some b =>
      rw [h] at hi
      exact hv i b hi
  · intro z hz
    rw [pairedDet_eval]
    simpa only [smul_add, mul_comm q, mul_smul] using hcap z hz

end
end PachSelection
