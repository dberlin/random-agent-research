module

public import FitWalk
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# The walk graph of Theorem 8 contracts

Vertices are `𝔽_p^ℓ`; from each vertex the `p²` steps add `a (1, x, …, x^{ℓ-1})`.
The characters `z ↦ e(⟨b, z⟩ / p)` diagonalize the averaging operator; the eigenvalue
at `b` is the fraction of `x` at which the polynomial with coefficients `b` vanishes,
at most `(ℓ-1)/p` for `b ≠ 0`. Hence mean-zero functions contract by `(ℓ-1)/p` in
root mean square, and `WalkContraction` holds as soon as `16 t² (ℓ - 1) ≤ p`.
-/


namespace ThresholdCounting.Recover
open Finset ThresholdCounting.ImplicitRecovery

noncomputable section

variable (p ℓ : ℕ)

/-- The moment curve `x ↦ (1, x, …, x^{ℓ-1})`. -/
def curve (x : ZMod p) : Fin ℓ → ZMod p := fun j => x ^ (j : ℕ)

/-- The step labelled `(a, x)` adds `a • curve x`; loops and repeats are kept. -/
def curveStep (v : Fin ℓ → ZMod p) (g : ZMod p × ZMod p) : Fin ℓ → ZMod p :=
  v + g.1 • curve p ℓ g.2

variable {p ℓ} [Fact p.Prime]

instance : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩

/-- The additive character `z ↦ e(⟨b, z⟩ / p)`. -/
def chi (b z : Fin ℓ → ZMod p) : ℂ := ZMod.stdAddChar (b ⬝ᵥ z)

theorem chi_add (b z w : Fin ℓ → ZMod p) : chi b (z + w) = chi b z * chi b w := by
  simp [chi, dotProduct_add, AddChar.map_add_eq_mul]

theorem chi_zero_left (z : Fin ℓ → ZMod p) : chi 0 z = 1 := by
  simp [chi]

theorem star_std (x : ZMod p) : star (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv,
    Circle.coe_inv_eq_conj, Complex.star_def]

theorem star_chi (b z : Fin ℓ → ZMod p) : star (chi b z) = chi b (-z) := by
  simp [chi, star_std, dotProduct_neg]

theorem std_sum (c : Fin ℓ → ZMod p) :
    ZMod.stdAddChar (∑ j, c j) = ∏ j, ZMod.stdAddChar (c j) := by
  classical
  induction (univ : Finset (Fin ℓ)) using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, AddChar.map_add_eq_mul, ih]

/-- Orthogonality: summing a character over all frequencies detects zero. -/
theorem sum_chi (w : Fin ℓ → ZMod p) :
    ∑ b, chi b w = if w = 0 then (p : ℂ) ^ ℓ else 0 := by
  classical
  have h1 : ∑ b, chi b w = ∏ j, ∑ s : ZMod p, ZMod.stdAddChar (s * w j) := by
    rw [Fintype.prod_sum]
    exact sum_congr rfl fun b _ => std_sum _
  rw [h1]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card]
  split
  · next h => simp [h]
  · next h =>
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hj' : w j ≠ 0 := hj
    exact prod_eq_zero (mem_univ j) (by simp [hj'])

/-- The (unnormalized) Fourier transform. -/
def ft (h : (Fin ℓ → ZMod p) → ℂ) (b : Fin ℓ → ZMod p) : ℂ := ∑ z, h z * chi b (-z)

theorem ft_zero (h : (Fin ℓ → ZMod p) → ℂ) : ft h 0 = ∑ z, h z := by
  simp [ft, chi_zero_left]

/-- Parseval's identity. -/
theorem parseval (h : (Fin ℓ → ZMod p) → ℂ) :
    ∑ b, ‖ft h b‖ ^ 2 = (p : ℝ) ^ ℓ * ∑ z, ‖h z‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.mul_conj', ← Complex.star_def]
  have hexp (b : Fin ℓ → ZMod p) : ft h b * star (ft h b) =
      ∑ z, ∑ w, h z * star (h w) * chi b (-z + w) := by
    simp only [ft, star_sum, star_mul', star_chi, neg_neg, sum_mul_sum, chi_add]
    refine sum_congr rfl fun z _ => sum_congr rfl fun w _ => by ring
  simp only [hexp]
  rw [sum_comm]
  simp only [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_chi, neg_add_eq_zero]
  simp [mul_comm]

/-- The averaging operator over the `p²` steps. -/
def avgStep (f : (Fin ℓ → ZMod p) → ℂ) (v : Fin ℓ → ZMod p) : ℂ :=
  ((p : ℂ) * p)⁻¹ * ∑ g : ZMod p × ZMod p, f (curveStep p ℓ v g)

/-- The eigenvalue at frequency `b`. -/
def eigen (b : Fin ℓ → ZMod p) : ℂ :=
  ((p : ℂ) * p)⁻¹ * ∑ g : ZMod p × ZMod p, chi b (g.1 • curve p ℓ g.2)

theorem ft_avgStep (f : (Fin ℓ → ZMod p) → ℂ) (b : Fin ℓ → ZMod p) :
    ft (avgStep f) b = eigen b * ft f b := by
  let sh : ZMod p × ZMod p → Fin ℓ → ZMod p := fun g => g.1 • curve p ℓ g.2
  calc ft (avgStep f) b = ((p : ℂ) * p)⁻¹ * ∑ g, ∑ z, f (z + sh g) * chi b (-z) := by
        simp only [ft, avgStep, curveStep, mul_sum, sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ((p : ℂ) * p)⁻¹ * ∑ g, chi b (sh g) * ft f b := by
        congr 1
        refine sum_congr rfl fun g _ => ?_
        have hshift := Fintype.sum_equiv (Equiv.addRight (sh g))
          (fun z => f (z + sh g) * chi b (-z))
          (fun z => f z * chi b (-z + sh g)) (fun z => by simp)
        rw [hshift, ft, mul_sum]
        refine sum_congr rfl fun z _ => ?_
        rw [chi_add]
        ring
    _ = eigen b * ft f b := by
        simp only [eigen, ← sum_mul, mul_assoc]
        rfl

/-- The eigenvalue counts the roots of the polynomial with coefficients `b`. -/
theorem eigen_eq (b : Fin ℓ → ZMod p) :
    eigen b = ((univ.filter fun x : ZMod p => b ⬝ᵥ curve p ℓ x = 0).card : ℂ) / p := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1 : ∑ g : ZMod p × ZMod p, chi b (g.1 • curve p ℓ g.2) =
      ∑ x : ZMod p, ∑ a : ZMod p, ZMod.stdAddChar (a * (b ⬝ᵥ curve p ℓ x)) := by
    rw [Fintype.sum_prod_type, sum_comm]
    simp [chi, dotProduct_smul, smul_eq_mul]
  rw [eigen, h1]
  simp only [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar p), ZMod.card, Nat.cast_ite,
    Nat.cast_zero]
  rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  field_simp

open Polynomial in
/-- A nonzero coefficient vector of length `ℓ` vanishes at most at `ℓ - 1` points. -/
theorem card_curve_roots {b : Fin ℓ → ZMod p} (hb : b ≠ 0) :
    (univ.filter fun x : ZMod p => b ⬝ᵥ curve p ℓ x = 0).card ≤ ℓ - 1 := by
  classical
  let P : (ZMod p)[X] := ∑ j : Fin ℓ, C (b j) * X ^ (j : ℕ)
  have hcoeff (j : Fin ℓ) : P.coeff j = b j := by
    simp only [P, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_eq_single j (fun i _ hij => ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h).symm hij))
      (by simp)]
    simp
  have hP : P ≠ 0 := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    intro h0
    exact hj (by rw [← hcoeff, h0]; simp)
  have heval (x : ZMod p) : P.eval x = b ⬝ᵥ curve p ℓ x := by
    simp [P, eval_finsetSum, dotProduct, curve]
  have hdeg : P.natDegree ≤ ℓ - 1 := by
    refine natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  refine le_trans (card_le_degree_of_subset_roots ?_) hdeg
  intro x hx
  rw [mem_roots hP, IsRoot.def, heval]
  exact (mem_filter.mp hx).2

theorem eigen_real (b : Fin ℓ → ZMod p) :
    ∃ μ : ℝ, eigen b = μ ∧ 0 ≤ μ ∧ (b ≠ 0 → μ ≤ ((ℓ - 1 : ℕ) : ℝ) / p) := by
  refine ⟨((univ.filter fun x : ZMod p => b ⬝ᵥ curve p ℓ x = 0).card : ℝ) / p, ?_, by positivity, ?_⟩
  · rw [eigen_eq]; push_cast; rfl
  · intro hb
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact div_le_div_of_nonneg_right (by exact_mod_cast card_curve_roots hb) hp.le

/-- **Contraction**: on mean-zero functions the averaging operator contracts the
squared norm by `((ℓ - 1)/p)²`. -/
theorem avgStep_contract (g : (Fin ℓ → ZMod p) → ℂ) (hg : ∑ z, g z = 0) :
    ∑ v, ‖avgStep g v‖ ^ 2 ≤ (((ℓ - 1 : ℕ) : ℝ) / p) ^ 2 * ∑ v, ‖g v‖ ^ 2 := by
  have hp : (0 : ℝ) < (p : ℝ) ^ ℓ := by
    have : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    positivity
  refine le_of_mul_le_mul_left ?_ hp
  rw [← parseval, mul_left_comm, ← parseval, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [ft_avgStep, norm_mul]
  obtain ⟨μ, hμ, h0, hle⟩ := eigen_real b
  rw [hμ, Complex.norm_real, Real.norm_of_nonneg h0, mul_pow]
  by_cases hb : b = 0
  · subst hb; simp [ft_zero, hg]
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (hle hb) 2) (sq_nonneg _)

/-- **The walk graph satisfies `WalkContraction`** whenever `16 t² (ℓ - 1) ≤ p`. -/
theorem curve_contraction (t : ℕ) (h : 16 * t ^ 2 * (ℓ - 1) ≤ p) :
    WalkContraction (curveStep p ℓ) t := by
  classical
  intro f m hm
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hG : (Fintype.card (ZMod p × ZMod p) : ℝ) = (p : ℝ) * p := by
    simp [Fintype.card_prod, ZMod.card]
  let g : (Fin ℓ → ZMod p) → ℂ := fun v => ((f v - m : ℝ) : ℂ)
  have hg : ∑ z, g z = 0 := by
    simp only [g, ← Complex.ofReal_sum, sum_sub_distrib, hm, sum_const, card_univ,
      nsmul_eq_mul]
    simp
  have havg (v : Fin ℓ → ZMod p) :
      ‖avgStep g v‖ ^ 2 = ((Fintype.card (ZMod p × ZMod p) : ℝ)⁻¹ *
        ∑ gg, f (curveStep p ℓ v gg) - m) ^ 2 := by
    have hpp : (p : ℝ) * p ≠ 0 := by positivity
    have : avgStep g v = (((Fintype.card (ZMod p × ZMod p) : ℝ)⁻¹ *
        ∑ gg, f (curveStep p ℓ v gg) - m : ℝ) : ℂ) := by
      rw [hG]
      simp only [avgStep, g, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_sum, Complex.ofReal_natCast, sum_sub_distrib, sum_const, card_univ,
        Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul]
      have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      field_simp
    rw [this, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hgn (v : Fin ℓ → ZMod p) : ‖g v‖ ^ 2 = (f v - m) ^ 2 := by
    show ‖((f v - m : ℝ) : ℂ)‖ ^ 2 = _
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hc := avgStep_contract g hg
  simp only [havg, hgn] at hc
  have hvar : ∑ v, (f v - m) ^ 2 ≤ ∑ v, f v ^ 2 := by
    have : ∑ v, (f v - m) ^ 2 = ∑ v, f v ^ 2 - (Fintype.card (Fin ℓ → ZMod p) : ℝ) * m ^ 2 := by
      simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hm, sum_const,
        card_univ, nsmul_eq_mul]
      ring
    rw [this]
    have : (0 : ℝ) ≤ (Fintype.card (Fin ℓ → ZMod p) : ℝ) * m ^ 2 := by positivity
    linarith
  have hlam : (16 * (t : ℝ) ^ 2) ^ 2 * (((ℓ - 1 : ℕ) : ℝ) / p) ^ 2 ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by positivity)
    rw [mul_div_assoc', div_le_one hp]
    exact_mod_cast h
  calc (16 * (t : ℝ) ^ 2) ^ 2 * ∑ v, ((Fintype.card (ZMod p × ZMod p) : ℝ)⁻¹ *
          ∑ gg, f (curveStep p ℓ v gg) - m) ^ 2
      ≤ (16 * (t : ℝ) ^ 2) ^ 2 * ((((ℓ - 1 : ℕ) : ℝ) / p) ^ 2 * ∑ v, (f v - m) ^ 2) :=
        mul_le_mul_of_nonneg_left hc (by positivity)
    _ = ((16 * (t : ℝ) ^ 2) ^ 2 * (((ℓ - 1 : ℕ) : ℝ) / p) ^ 2) * ∑ v, (f v - m) ^ 2 := by ring
    _ ≤ 1 * ∑ v, f v ^ 2 :=
        mul_le_mul hlam hvar (sum_nonneg fun _ _ => sq_nonneg _) zero_le_one
    _ = _ := one_mul _

end

end ThresholdCounting.Recover
