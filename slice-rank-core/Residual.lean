module

public import Tests
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
noncomputable section
namespace SliceCore
open Classical Finset MvPolynomial
variable {I J V F σ : Type} [Fintype I] [Fintype V] [Field F]

/-- The output space left by a list of input equations. -/
def residual (T : (I → V) → F) (s : I) (slot : J → I) (f : J → V → F) :
    Submodule F (V → F) :=
  Submodule.span F {y | ∃ h, Meets slot f h ∧ output T s h = y}

abbrev constVec (σ : Type) (y : V → F) : V → MvPolynomial σ F := fun v => C (y v)

omit [Fintype V] in
theorem lift_span {B : Type} [Fintype B] {b : B → V → F} {y : V → F}
    (hy : y ∈ Submodule.span F (Set.range b)) :
    constVec σ y ∈ Submodule.span (MvPolynomial σ F) (Set.range (fun j => constVec σ (b j))) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hy
  refine (Submodule.mem_span_range_iff_exists_fun _).mpr ⟨fun j => C (c j), ?_⟩
  ext v : 1
  simp [constVec]

private theorem expand_at (h : V → MvPolynomial σ F) (v : V) :
    (∑ m ∈ univ.biUnion (fun u => (h u).support),
      monomial m (1 : F) * C ((h v).coeff m)) = h v := by
  simp only [mul_comm (monomial _ (1 : F)), C_mul_monomial, mul_one]
  refine (sum_subset (s₁ := (h v).support) (s₂ := univ.biUnion fun u => (h u).support)
    (fun m hm => mem_biUnion.mpr ⟨v, mem_univ _, hm⟩) ?_).symm.trans (support_sum_monomial_coeff _)
  intro m _ hn
  simp [notMem_support_iff.mp hn]

/-- Coefficient extraction is done separately in each slot. In particular, no
polynomial identity is inferred from agreement on points of a finite field. -/
theorem output_lift {T : (I → V) → F} {s : I} {slot : J → I} {f : J → V → F}
    {h : I → V → MvPolynomial σ F} (meet : Meets slot (fun j => constVec σ (f j)) h)
    {B : Type} [Fintype B] {b : B → V → F}
    (hb : Submodule.span F (Set.range b) = residual T s slot f) :
    output (fun x => C (T x)) s h ∈
      Submodule.span (MvPolynomial σ F) (Set.range (fun j => constVec σ (b j))) := by
  let S := univ.erase s
  let M (i : I) := univ.biUnion fun v => (h i v).support
  let lift (p : ∀ i, i ∈ S → σ →₀ ℕ) (i : I) := if hi : i ∈ S then p i hi else 0
  let H (p : ∀ i, i ∈ S → σ →₀ ℕ) (i : I) (v : V) := (h i v).coeff (lift p i)
  let w (p : ∀ i, i ∈ S → σ →₀ ℕ) := ∏ i ∈ S.attach, monomial (p i.1 i.2) (1 : F)
  have valid (p : ∀ i, i ∈ S → σ →₀ ℕ) : Meets slot f (H p) := by
    intro j
    have e := congrArg (fun u : MvPolynomial σ F => u.coeff (lift p (slot j))) (meet j)
    simpa [H, dotProduct, constVec, coeff_sum, coeff_C_mul] using e
  have prod (x : I → V) : (∏ i ∈ S, h i (x i)) =
      ∑ p ∈ S.pi M, w p * C (∏ i ∈ S, H p i (x i)) := by
    conv_lhs => enter [2, i]; rw [← expand_at (h i) (x i)]
    rw [prod_sum (κ := fun _ => σ →₀ ℕ) S M]
    apply sum_congr rfl
    intro p _
    rw [prod_mul_distrib, map_prod, ← prod_attach S (fun i => C (H p i (x i)))]
    congr 1
    apply prod_congr rfl
    intro i _
    simp only [H, lift, dite_eq_left i.property]
  have expand : output (fun x => C (T x)) s h =
      ∑ p ∈ S.pi M, w p • constVec σ (output T s (H p)) := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, constVec, output, map_sum, mul_sum]
    rw [sum_comm (s := S.pi M)]
    apply sum_congr rfl
    intro x _
    by_cases hx : x s = v
    · simp only [ite_eq_left hx, map_mul]
      rw [prod x, mul_sum]
      apply sum_congr rfl
      intro p _
      rw [mul_left_comm]
    · simp [hx]
  rw [expand]
  apply Submodule.sum_mem
  intro p _
  apply Submodule.smul_mem
  apply lift_span
  rw [hb]
  exact Submodule.subset_span ⟨H p, valid p, rfl⟩

/-- If a list in the extended span specializes to the original basis, any
polynomial linear functional killing the list kills the constant basis too. -/
theorem specialize_basis {B : Type} [Fintype B] {b : B → V → F}
    (li : LinearIndependent F b) (Y : B → V → MvPolynomial σ F)
    (mem : ∀ i, Y i ∈ Submodule.span (MvPolynomial σ F) (Set.range (fun j => constVec σ (b j))))
    (z : σ → F) (spec : ∀ i v, eval z (Y i v) = b i v)
    (p : V → MvPolynomial σ F) (ann : ∀ i, p ⬝ᵥ Y i = 0) :
    ∀ i, p ⬝ᵥ constVec σ (b i) = 0 := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun _).mp (mem i)
  let D : Matrix B B (MvPolynomial σ F) := Matrix.of a
  have specD : (eval z).mapMatrix D = 1 := by
    ext i j
    have row : ∑ l, eval z (a i l) • b l = b i := by
      funext v
      have h := congrArg (fun u : V → MvPolynomial σ F => eval z (u v)) (ha i)
      simpa [constVec, spec] using h
    have uniq : ∀ l, eval z (a i l) - (if i = l then (1 : F) else 0) = 0 := by
      apply Fintype.linearIndependent_iff.mp li
      simp [sub_smul, sum_sub_distrib, row, ite_smul]
    exact (sub_eq_zero.mp (uniq j)).trans Matrix.one_apply.symm
  have det : D.det ≠ 0 := by
    intro he
    have eq := congrArg (eval z) he
    rw [RingHom.map_det, specD, Matrix.det_one, map_zero] at eq
    exact one_ne_zero eq
  have kill : D.mulVec (fun i => p ⬝ᵥ constVec σ (b i)) = D.mulVec 0 := by
    rw [Matrix.mulVec_zero]
    funext i
    have h := ann i
    rw [← ha i, dotProduct_sum] at h
    simp only [dotProduct_smul, smul_eq_mul] at h
    simpa only [Matrix.mulVec, D, Matrix.of_apply, dotProduct, Pi.zero_apply] using h
  exact congrFun (Matrix.mulVec_injective_of_det_ne_zero det kill)

#print axioms output_lift
#print axioms specialize_basis

end SliceCore
