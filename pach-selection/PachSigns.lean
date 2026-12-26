module

public import PachIteration

@[expose] public section

namespace PachSelection

open MvPolynomial

variable {d : ℕ}

/-- Identifying the first pair adds coefficients of monomials with the same image. -/
theorem groupedStep_coeff_nonneg {p : GroupedPolynomial (d + 1)}
    (h : ∀ m, 0 ≤ p.coeff m) (m) : 0 ≤ (groupedStep p).coeff m := by
  rw [groupedStep, groupedHead, optionEquivLeft_coeff_coeff, p.as_sum, map_sum, coeff_sum]
  refine Finset.sum_nonneg fun n _ => ?_
  rw [rename_monomial, coeff_monomial]
  split
  · exact h n
  · exact le_rfl

/-- On the nonnegative orthant, evaluation is nonnegative and increasing in each variable. -/
private theorem eval_nonneg_and_mono {σ : Type*} {p : MvPolynomial σ ℝ}
    (h : ∀ m, 0 ≤ p.coeff m) {f g : σ → ℝ} (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) :
    0 ≤ eval f p ∧ eval f p ≤ eval g p := by
  rw [eval_eq, eval_eq]
  have hpow (m : σ →₀ ℕ) (i) (_ : i ∈ m.support) := pow_nonneg (hf i) (m i)
  constructor
  · exact Finset.sum_nonneg fun m _ => mul_nonneg (h m) (Finset.prod_nonneg (hpow m))
  · exact Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (hpow m) fun i _ => pow_le_pow_left₀ (hf i) (hfg i) _) (h m)

/-- The signs required of a grouped slice follow from coefficientwise nonnegativity. -/
theorem groupedSlice_signs {p : GroupedPolynomial (d + 1)} {x y : Fin d → ℝ}
    {A B : Polynomial ℝ} (h : ∀ m, 0 ≤ p.coeff m)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hslice : ∀ u v : ℝ, groupedEval p (Fin.cons u x) (Fin.cons v y) =
      A.eval v + u * B.eval v) :
    0 ≤ A.coeff 0 ∧ 0 ≤ B.coeff 0 ∧ 0 ≤ A.coeff 1 ∧
      (0 < A.coeff 0 → ∀ t : ℝ, 0 ≤ t → 0 < A.eval t) := by
  have hmono (u v s t : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hus : u ≤ s) (hvt : v ≤ t) :
      0 ≤ A.eval v + u * B.eval v ∧ A.eval v + u * B.eval v ≤ A.eval t + s * B.eval t := by
    rw [← hslice, ← hslice]
    apply eval_nonneg_and_mono h
    · simp [Sum.forall, Fin.forall_fin_succ, hu, hv, fun i => (hx i).le, fun i => (hy i).le]
    · simp [Sum.forall, Fin.forall_fin_succ, hus, hvt]
  have hab := hmono 0 0 1 0 le_rfl le_rfl zero_le_one le_rfl
  simp only [zero_mul, one_mul, add_zero, le_add_iff_nonneg_right] at hab
  have ha : MonotoneOn (fun v => A.eval v) (Set.Ici 0) := by
    intro v hv t _ hvt
    simpa only [zero_mul, add_zero] using (hmono 0 v 0 t le_rfl hv le_rfl hvt).2
  rw [Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_zero_eq_eval_zero]
  refine ⟨hab.1, hab.2, ?_, fun h₀ t ht => h₀.trans_le (ha Set.self_mem_Ici ht ht)⟩
  have hd := ha.derivWithin_nonneg (x := 0)
  rw [(A.hasDerivAt 0).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),
    ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative] at hd
  simpa using hd

end PachSelection
