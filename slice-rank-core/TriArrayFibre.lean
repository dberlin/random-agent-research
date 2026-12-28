module

public import PartitionBias
public import TriMeanFibre
import Mathlib.Tactic.FinCases

/-! For three slots the zero-functional event is a cylinder over the
zero fibre of the curried map. Its third input has no effect on the density. -/
@[expose] public section
noncomputable section
namespace SliceCore.Rect.Phase
open Classical Finset

variable {F : Type} [Field F] {V : Fin 3 → Type}

private def threeInputs : Inputs V F ≃ ((V 1 → F) × (V 0 → F)) × (V 2 → F) where
  toFun x := ((x 1, x 0), x 2)
  invFun p := by
    intro i
    refine Fin.cases p.1.2 ?_ i
    intro j
    refine Fin.cases p.1.1 ?_ j
    intro k
    exact Fin.cases p.2 (fun i => i.elim0) k
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv _ := rfl

variable [Fintype F] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (T : (∀ i, V i) → F)
    (L : (V 0 → F) →ₗ[F] (V 1 → F) →ₗ[F] (V 2 → F) →ₗ[F] F)
    (agree : ∀ x : Inputs V F, L (x 0) (x 1) (x 2) = eval T x)

omit [Fintype F] [∀ i, DecidableEq (V i)] in
include agree in
private theorem event (x : Inputs V F) :
    (∀ u, eval T (Function.update x 2 u) = 0) ↔ x 0 ∈ LinearMap.ker (L.flip (x 1)) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h
    apply LinearMap.ext
    intro u
    have hu := h u
    rw [← agree, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self] at hu
    exact hu
  · intro h u
    have hu : L (x 0) (x 1) u = 0 := DFunLike.congr_fun h u
    rw [← agree, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2), Function.update_self]
    exact hu

private def cylinder (agree : ∀ x : Inputs V F, L (x 0) (x 1) (x 2) = eval T x) : {x : Inputs V F // ∀ u, eval T (Function.update x 2 u) = 0} ≃
    TriMean.Fibre L × (V 2 → F) where
  toFun p := (⟨p.val 1, p.val 0, (event T L agree p.val).mp p.property⟩, p.val 2)
  invFun p := ⟨threeInputs.symm ((p.1.1, p.1.2.val), p.2),
    (event T L agree _).mpr p.1.2.property⟩
  left_inv p := Subtype.ext (threeInputs.symm_apply_apply p.val)
  right_inv _ := rfl

include agree in
theorem third_zero_density : zeroProbability T 2 =
    (Fintype.card (TriMean.Fibre L) : ℝ) /
      (Fintype.card (V 0 → F) * (Fintype.card (V 1 → F) : ℝ)) := by
  -- The generic axis type in zeroProbability uses classical equality.
  have eq : (fun i j : Fin 3 => Classical.propDecidable (i = j)) =
      (inferInstance : DecidableEq (Fin 3)) := Subsingleton.elim _ _
  rw [zeroProbability, eq, sum_boole, ← Fintype.card_subtype]
  rw [Fintype.card_congr (cylinder T L agree),
    Fintype.card_congr (threeInputs (V := V) (F := F)), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_prod, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity : (Fintype.card (V 2 → F) : ℝ) ≠ 0), mul_comm]

include agree in
theorem analyticRank_curried : analyticRank T = TriMean.analyticRank L := by
  have : Nontrivial (AddChar F ℂ) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AddChar.card_eq]; exact Fintype.one_lt_card)
  obtain ⟨χ,hχ⟩ := exists_ne (1 : AddChar F ℂ)
  have same (i : Fin 3) : zeroProbability T i = zeroProbability T 2 := by
    apply Complex.ofReal_injective
    rw [← bias_eq_zeroProbability χ T hχ i, ← bias_eq_zeroProbability χ T hχ 2]
  rw [analyticRank, same, third_zero_density T L agree, TriMean.analyticRank]

#print axioms third_zero_density
#print axioms analyticRank_curried
end SliceCore.Rect.Phase
