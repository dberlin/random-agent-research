module

public import Mathlib
public import PachSlope

@[expose] public section

namespace PachSelection

open MvPolynomial

/-- The two copies of `Fin d` index the rank-one and perturbation variables. -/
abbrev GroupedPolynomial (d : ℕ) := MvPolynomial (Fin d ⊕ Fin d) ℝ

variable {d : ℕ}

noncomputable def groupedEval (p : GroupedPolynomial d) (x y : Fin d → ℝ) : ℝ :=
  eval (Sum.elim x y) p

/-- Set both variables of each pair to the corresponding `zᵢ`. -/
noncomputable def groupedDiagonal (p : GroupedPolynomial d) : MvPolynomial (Fin d) ℝ :=
  rename (Sum.elim id id) p

/-- Identify just the first pair with the indeterminate of a univariate polynomial. -/
noncomputable def groupedHead (p : GroupedPolynomial (d + 1)) : Polynomial (GroupedPolynomial d) :=
  optionEquivLeft ℝ _ (rename (Sum.elim
    (Fin.cases none (fun i => some (Sum.inl i)))
    (Fin.cases none (fun i => some (Sum.inr i)))) p)

noncomputable def groupedStep (p : GroupedPolynomial (d + 1)) : GroupedPolynomial d :=
  (groupedHead p).coeff 1

theorem groupedHead_eval (p : GroupedPolynomial (d + 1)) (x y : Fin d → ℝ) (s : ℝ) :
    ((groupedHead p).map (eval (Sum.elim x y))).eval s =
      groupedEval p (Fin.cons s x) (Fin.cons s y) := by
  rw [groupedHead, ← optionEquivLeft_elim_eval, eval_rename, groupedEval]
  congr 2
  funext i
  rcases i with i | i <;> cases i using Fin.cases <;> simp

/-- The coefficient of `s` in `A(s) + s B(s)` is exactly what survives the step. -/
theorem groupedStep_eval {p : GroupedPolynomial (d + 1)} {x y : Fin d → ℝ}
    {A B : Polynomial ℝ}
    (hslice : ∀ u v : ℝ, groupedEval p (Fin.cons u x) (Fin.cons v y) =
      A.eval v + u * B.eval v) :
    groupedEval (groupedStep p) x y = B.coeff 0 + A.coeff 1 := by
  have heq : (groupedHead p).map (eval (Sum.elim x y)) = A + Polynomial.X * B := by
    apply Polynomial.funext
    intro s
    rw [groupedHead_eval, hslice, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]
  rw [groupedEval, groupedStep, ← Polynomial.coeff_map, heq, Polynomial.coeff_add, add_comm]
  simp

theorem groupedDiagonal_eval (p : GroupedPolynomial d) (z : Fin d → ℝ) :
    eval z (groupedDiagonal p) = groupedEval p z z := by
  rw [groupedDiagonal, eval_rename, groupedEval]
  congr 2
  funext i
  cases i <;> rfl

/-- Diagonalization commutes with extracting the first pair. -/
theorem groupedDiagonal_step (p : GroupedPolynomial (d + 1)) :
    groupedDiagonal (groupedStep p) = (finSuccEquiv ℝ d (groupedDiagonal p)).coeff 1 := by
  apply MvPolynomial.funext
  intro z
  have heq : (groupedHead p).map (eval (Sum.elim z z)) =
      (finSuccEquiv ℝ d (groupedDiagonal p)).map (eval z) := by
    apply Polynomial.funext
    intro s
    rw [groupedHead_eval, ← eval_eq_eval_mv_eval', groupedDiagonal_eval]
  rw [groupedDiagonal_eval, groupedEval, groupedStep, ← Polynomial.coeff_map, heq,
    Polynomial.coeff_map]

/-- The exponent vector of the product of all remaining variables. -/
noncomputable def groupedExponent (d : ℕ) : Fin d →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun _ => 1)

/-- The desired coefficient is invariant under the actual polynomial extraction. -/
theorem groupedCoefficient_step (p : GroupedPolynomial (d + 1)) :
    (groupedDiagonal (groupedStep p)).coeff (groupedExponent d) =
      (groupedDiagonal p).coeff (groupedExponent (d + 1)) := by
  rw [groupedDiagonal_step, finSuccEquiv_coeff_coeff]
  congr 1
  ext i
  cases i using Fin.cases <;> simp [groupedExponent]

theorem groupedCoefficient_zero (p : GroupedPolynomial 0) :
    (groupedDiagonal p).coeff (groupedExponent 0) = groupedEval p 0 0 := by
  rw [← groupedDiagonal_eval, eval_zero, constantCoeff_eq,
    show groupedExponent 0 = 0 by ext i; exact Fin.elim0 i]

/-- Local structural data only. Each successive slice is taken from the polynomial
obtained by the preceding extraction, not from an independently chosen family. -/
def GroupedSlices : {n : ℕ} → GroupedPolynomial n → Prop
  | 0, _ => True
  | _ + 1, p =>
    (∀ x y, (∀ i, 0 < x i) → (∀ i, 0 < y i) → ∃ A B : Polynomial ℝ,
      (∀ u v : ℝ, groupedEval p (Fin.cons u x) (Fin.cons v y) = A.eval v + u * B.eval v) ∧
      0 ≤ A.coeff 0 ∧ 0 ≤ B.coeff 0 ∧ 0 ≤ A.coeff 1 ∧
      (0 < A.coeff 0 → ∃ n : ℕ, ∃ r : Fin n → ℝ, (∀ j, 0 ≤ r j) ∧
        ∀ v : ℝ, A.eval v = A.coeff 0 * ∏ j, (1 + r j * v)) ∧
      (0 < A.coeff 0 → AntitoneOn (fun v => B.eval v / A.eval v) (Set.Ici 0))) ∧
    GroupedSlices (groupedStep p)

/-- Propagate a uniform lower bound through one extraction, keeping the entire
remaining monomial. No minimizer or positivity of the lower bound is required. -/
theorem grouped_capacity_step {p : GroupedPolynomial (d + 1)} {q L : ℝ}
    (hs : GroupedSlices p) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hcap : ∀ z, (∀ i, 0 < z i) → L * (∏ i, z i) ≤ groupedEval p z (fun i => q * z i))
    (x : Fin d → ℝ) (hx : ∀ i, 0 < x i) :
    Real.exp (-q) * L * (∏ i, x i) ≤ groupedEval (groupedStep p) x (fun i => q * x i) := by
  rw [GroupedSlices] at hs
  obtain ⟨A, B, heq, ha, hb, hc, hf, hm⟩ := hs.1 x _ hx (fun i => mul_pos hq (hx i))
  rw [groupedStep_eval heq, Real.exp_neg, mul_assoc, inv_mul_le_iff₀ (Real.exp_pos _),
    mul_comm (Real.exp q)]
  refine grouped_polynomial_elimination ha hb hc hq hq₁ ?_ hf hm
  intro u hu
  have h := hcap (Fin.cons u x) (by simp [Fin.forall_fin_succ, hu, hx])
  have hv : (fun i => q * (Fin.cons u x : Fin (d + 1) → ℝ) i) =
      Fin.cons (u * q) (fun i => q * x i) := by
    funext i
    cases i using Fin.cases <;> simp [mul_comm]
  rw [hv, heq, Fin.prod_univ_succ, Fin.cons_zero] at h
  simpa only [Fin.cons_succ, mul_assoc, mul_comm, mul_left_comm] using h

/-- The grouped coefficient estimate of §7.2 from any initial capacity lower bound. -/
theorem grouped_coefficient_lower_bound {p : GroupedPolynomial d} {q L : ℝ}
    (hs : GroupedSlices p) (hq : 0 < q) (hq₁ : q ≤ 1)
    (hcap : ∀ z, (∀ i, 0 < z i) → L * (∏ i, z i) ≤ groupedEval p z (fun i => q * z i)) :
    Real.exp (-(q * d)) * L ≤ (groupedDiagonal p).coeff (groupedExponent d) := by
  induction d generalizing L with
  | zero =>
    rw [groupedCoefficient_zero]
    have h := hcap 0 (fun i => Fin.elim0 i)
    rw [show (fun i => q * (0 : Fin 0 → ℝ) i) = 0 from Subsingleton.elim _ _] at h
    simpa using h
  | succ d ih =>
    have hstep := grouped_capacity_step hs hq hq₁ hcap
    rw [GroupedSlices] at hs
    rw [← groupedCoefficient_step, Nat.cast_succ, mul_add, mul_one, neg_add, Real.exp_add,
      mul_assoc]
    exact ih hs.2 hstep

/-- Ratios on the positive orthant used to define the perturbed capacity. -/
def groupedRatios (p : GroupedPolynomial d) (q : ℝ) : Set ℝ :=
  {r | ∃ z : Fin d → ℝ, (∀ i, 0 < z i) ∧ r = groupedEval p z (fun i => q * z i) / ∏ i, z i}

/-- The infimum form of the estimate. Even if only the three local coefficients
are known nonnegative, the first extraction is nonnegative on the positive orthant. -/
theorem grouped_capacity_le_coefficient {p : GroupedPolynomial d} {q : ℝ}
    (hs : GroupedSlices p) (hq : 0 < q) (hq₁ : q ≤ 1) :
    Real.exp (-(q * d)) * sInf (groupedRatios p q) ≤
      (groupedDiagonal p).coeff (groupedExponent d) := by
  by_cases h : BddBelow (groupedRatios p q)
  · apply grouped_coefficient_lower_bound hs hq hq₁
    intro z hz
    exact (le_div_iff₀ (Finset.prod_pos fun i _ => hz i)).mp (csInf_le h ⟨z, hz, rfl⟩)
  rw [Real.sInf_of_not_bddBelow h, mul_zero]
  cases d with
  | zero =>
    exfalso
    apply h
    refine ⟨groupedEval p 0 0, ?_⟩
    rintro _ ⟨z, _, rfl⟩
    rw [show (fun i => q * z i) = 0 from Subsingleton.elim _ _,
      show z = 0 from Subsingleton.elim _ _]
    simp
  | succ d =>
    rw [GroupedSlices] at hs
    rw [← groupedCoefficient_step]
    have hzero : ∀ x, (∀ i, 0 < x i) →
        0 * (∏ i, x i) ≤ groupedEval (groupedStep p) x (fun i => q * x i) := by
      intro x hx
      obtain ⟨A, B, heq, _, hb, hc, _, _⟩ := hs.1 x _ hx (fun i => mul_pos hq (hx i))
      rw [zero_mul, groupedStep_eval heq]
      exact add_nonneg hb hc
    simpa only [mul_zero] using grouped_coefficient_lower_bound hs.2 hq hq₁ hzero

end PachSelection
