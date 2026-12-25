module

public import CliquePrice
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Module Submodule MvPolynomial Classical
variable {k I J O σ : Type} [Field k] [Fintype I] [Fintype J] {e t : ℕ}

/-- Matrix of the simultaneous tests on the parameter vector in `k^I`. -/
def tests (A : J → Matrix O I k) (y : Fin t → J → k) : Matrix (Fin t × O) I k :=
  Matrix.of fun p i => ∑ j, y p.1 j * A j p.2 i

def variableTests (A : J → Matrix O I k) (t : ℕ) : Matrix (Fin t × O) I (MvPolynomial (Fin t × J) k) :=
  Matrix.of fun p i => ∑ j, X (p.1,j) * C (A j p.2 i)

abbrev fractions (k σ : Type) [Field k] := FractionRing (MvPolynomial σ k)

def fails {F : Type} [Field F] (M : Matrix O I F) : Prop := ∃ v ≠ 0, M.mulVec v = 0

def genericFailure (A : J → Matrix O I k) (t : ℕ) : Prop :=
  fails ((variableTests A t).map (algebraMap (MvPolynomial (Fin t × J) k) (fractions k (Fin t × J))))

local notation "P" => MvPolynomial σ k
local notation "K" => fractions k σ

private theorem clear_vector (M : Matrix O I P)
    (h : fails (M.map (algebraMap P K))) : ∃ q ≠ 0, M.mulVec q = 0 := by
  obtain ⟨v,nz,kill⟩ := h
  obtain ⟨b,hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors P) v
  have ex (i : I) : ∃ q, algebraMap P K q = algebraMap P K b.val * v i := by
    rw [← Algebra.smul_def]
    exact hb i
  choose q hq using ex
  have inj := IsFractionRing.injective P K
  have nb : algebraMap P K b.val ≠ 0 := fun e =>
    nonZeroDivisors.ne_zero b.property (inj (e.trans (map_zero _).symm))
  refine ⟨q,?_,?_⟩
  · intro eq
    apply nz
    funext i
    have h := hq i
    rw [eq,Pi.zero_apply,map_zero] at h
    exact (mul_eq_zero.mp h.symm).resolve_left nb
  funext x
  apply inj
  change algebraMap P K (∑ i, M x i * q i) = algebraMap P K 0
  rw [map_sum, map_zero]
  calc
    _ = algebraMap P K b.val * (M.map (algebraMap P K)).mulVec v x := by
      simp only [Matrix.mulVec,dotProduct,Matrix.map_apply,Finset.mul_sum,map_mul,hq]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = 0 := by rw [kill, Pi.zero_apply, mul_zero]

/-- Generic-column necessity over every field. The common-kernel condition
says that `I` parametrizes a matrix space faithfully. -/
theorem generic_necessary (ht : 0 < t) (A : J → Matrix O I k)
    (joint : ∀ v, (∀ j, (A j).mulVecLin v = 0) → v = 0)
    (price : Price (fun j => (A j).mulVecLin) e) (h : genericFailure A t) :
    (if t ≤ e then t+1 else (2*t+1).choose t) ≤ Fintype.card I := by
  obtain ⟨q,nz,kill⟩ := clear_vector (variableTests A t) h
  have row (a : Fin t) (x : O) : ∑ j, X (a,j) * (∑ i, A j x i • q i) = 0 := by
    have hx := congrFun kill (a,x)
    simp only [variableTests,Matrix.mulVec,dotProduct, Matrix.of_apply, Finset.sum_mul,
      Pi.zero_apply] at hx
    rw [Finset.sum_comm] at hx
    simpa only [Finset.mul_sum, smul_eq_C_mul, mul_assoc] using hx
  obtain ⟨dim,pos,cost⟩ := polynomial_necessity ht Prod.mk (fun _ _ h => h) A joint price q nz row
  exact threshold ht dim pos cost

/-- Finite-dimensional rank criterion, also valid for empty axes. -/
theorem fails_iff (M : Matrix O I k) : fails M ↔ M.rank < Fintype.card I := by
  have rank := M.mulVecLin.finrank_range_add_finrank_ker
  change M.rank + finrank k M.mulVecLin.ker = _ at rank
  rw [Module.finrank_pi] at rank
  constructor
  · rintro ⟨v,nz,hv⟩
    have pos : finrank k M.mulVecLin.ker ≠ 0 := fun h =>
      nz ((M.mulVecLin.ker.eq_bot_iff.mp (Submodule.finrank_eq_zero.mp h)) v hv)
    omega
  intro lt
  by_contra h
  have zero : M.mulVecLin.ker = ⊥ := M.mulVecLin.ker.eq_bot_iff.mpr fun v hv =>
    by_contra fun nz => h ⟨v,nz,hv⟩
  rw [Submodule.finrank_eq_zero.mpr zero] at rank
  omega

variable [Fintype O]

omit [Fintype O] [Fintype I] in
private theorem eval_tests (A : J → Matrix O I k) (y : Fin t → J → k) :
    tests A y = (variableTests A t).map (eval (Function.uncurry y)) := by
  ext p i
  simp [tests,variableTests]

/-- The generic rank dominates every specialization. -/
theorem generic_to_ground (A : J → Matrix O I k) (h : genericFailure A t) (y : Fin t → J → k) :
    fails (tests A y) := by
  rw [fails_iff, eval_tests]
  apply lt_of_le_of_lt _ ((fails_iff _).mp h)
  apply Paired.rank_le_of_minors
  intro L _ _ u v nz
  rw [← RingHom.map_det_submatrix] at nz ⊢
  intro eq
  have zero := IsFractionRing.injective (MvPolynomial (Fin t × J) k) (fractions k (Fin t × J))
    (eq.trans (map_zero _).symm)
  exact nz (by rw [zero,map_zero])

/-- Over infinite fields a full generic minor survives at a ground-field point. -/
theorem generic_iff_ground [Infinite k] (A : J → Matrix O I k) :
    genericFailure A t ↔ ∀ y : Fin t → J → k, fails (tests A y) := by
  refine ⟨generic_to_ground A, fun h => ?_⟩
  let R := MvPolynomial (Fin t × J) k
  let F := fractions k (Fin t × J)
  let M := (variableTests A t).map (algebraMap R F)
  change fails M
  rw [fails_iff]
  by_contra! bad
  obtain ⟨L,u,hu,su,lu⟩ := exists_linearIndependent' F M.row
  let _ := Fintype.ofInjective u hu
  have height : M.rank = Fintype.card L := by
    rw [M.rank_eq_finrank_span_row, ← su, finrank_span_eq_card lu]
  let w := u ∘ Fintype.equivOfCardEq ((le_antisymm bad M.rank_le_card_width).trans height)
  have minor : (M.submatrix w id).det ≠ 0 := by
    rw [← Matrix.nonsingular_iff_det_ne_zero]
    exact Matrix.Nonsingular.of_linearIndependent_row (lu.comp _ (Equiv.injective _))
  apply minor
  unfold M
  rw [← RingHom.map_det_submatrix]
  suffices ((variableTests A t).submatrix w id).det = 0 by rw [this,map_zero]
  apply MvPolynomial.funext
  intro a
  rw [map_zero, RingHom.map_det_submatrix]
  by_contra nz
  have lt := (fails_iff _).mp (h (Function.curry a))
  rw [eval_tests,Function.uncurry_curry] at lt
  exact lt.not_ge ((Matrix.rank_of_det_ne_zero nz).ge.trans (Matrix.rank_submatrix_le _ _ _))

#check generic_necessary
#print axioms generic_necessary
#check fails_iff
#print axioms fails_iff
#check generic_to_ground
#print axioms generic_to_ground
#check generic_iff_ground
#print axioms generic_iff_ground
end SliceCore.Block.JointKernel.Clique
