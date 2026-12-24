module
public import WeightedRotationProduct
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Rotation
open Finset
open scoped InnerProductSpace TensorProduct Classical

variable {N : ℕ} {H G : Room}

/-- Distinct bit values in distinct slots on each side. Across the two sides
exactly the disagreements occupy the same slot. -/
def tag (s a : Bool) : EuclideanSpace ℝ Bool :=
  WithLp.toLp 2 fun b => if b = (if s then !a else a) then (if s then 1 else -sgn a) else 0

private theorem tag_same (s a b : Bool) : ⟪tag s a, tag s b⟫_ℝ = if a = b then 1 else 0 := by
  rw [PiLp.inner_apply]
  cases s <;> cases a <;> cases b <;> norm_num [tag, sgn]

private theorem tag_cross (a b : Bool) :
    ⟪tag false a, tag true b⟫_ℝ = if a ≠ b then -sgn a else 0 := by
  rw [PiLp.inner_apply]
  cases a <;> cases b <;> norm_num [tag, sgn]

private theorem expand {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t u : Fin N → ℝ) (F G : Cube (Fin N) → E) :
    ⟪∑ z, amp t z • F z, ∑ w, amp u w • G w⟫_ℝ =
      ∑ z, ∑ w, amp t z * (amp u w * ⟪F z,G w⟫_ℝ) := by
  rw [sum_inner]
  refine sum_congr rfl fun z _ => ?_
  rw [inner_sum]
  exact sum_congr rfl fun w _ => by rw [real_inner_smul_left, real_inner_smul_right]

abbrev Space (N : ℕ) (H G : Room) :=
  (H.E ⊗[ℝ] EuclideanSpace ℝ (Cube (Fin N))) ⊗[ℝ] (EuclideanSpace ℝ Bool ⊗[ℝ] G.E)

def scatter (s : Bool) (t : Fin N → ℝ) (i : Fin N) (U : Cube (Fin N) → Fin N → H.E)
    (p : G.E) : Space N H G :=
  ∑ z, amp t z • ((U z i ⊗ₜ[ℝ] middle t i z) ⊗ₜ[ℝ] (tag s (z i) ⊗ₜ[ℝ] p))

theorem scatter_norm (s : Bool) (t : Fin N → ℝ) (i : Fin N) (U : Cube (Fin N) → Fin N → H.E)
    (p : G.E) : ‖scatter (H:=H) (G:=G) s t i U p‖^2 =
      ∑ z, (amp t z)^2 * ‖U z i‖^2 * ‖p‖^2 := by
  refine (real_inner_self_eq_norm_sq (scatter (H:=H) (G:=G) s t i U p)).symm.trans ?_
  unfold scatter
  refine (expand (E:=Space N H G) t t _ _).trans ?_
  refine sum_congr rfl fun z _ => ?_
  rw [sum_eq_single z]
  · simp only [TensorProduct.inner_tmul, tag_same, middle_same t i z z rfl, ite_true]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    ring
  · intro w _ ne
    simp only [TensorProduct.inner_tmul, tag_same]
    by_cases e : z i = w i
    · rw [middle_same t i z w e, ite_eq_right (Ne.symm ne)]; ring
    · rw [ite_eq_right e]; ring
  · simp

theorem scatter_cross (t u : Fin N → ℝ) (i : Fin N)
    (U V : Cube (Fin N) → Fin N → H.E) (p q : G.E)
    (factor : ∀ a, overlap (t i) (u i) a (!a) = (t i-u i)*(-sgn a)*⟪p,q⟫_ℝ) :
    (t i-u i) * ⟪scatter (H:=H) (G:=G) false t i U p, scatter (H:=H) (G:=G) true u i V q⟫_ℝ =
    ∑ z, ∑ w, amp t z * amp u w * kernel t u z w *
      (if z i ≠ w i then ⟪U z i, V w i⟫_ℝ else 0) := by
  unfold scatter
  refine (congrArg ((t i-u i) * ·) (expand (E:=Space N H G) t u _ _)).trans ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun w _ => ?_
  simp only [TensorProduct.inner_tmul, tag_cross, middle_inner]
  by_cases e : z i ≠ w i
  · have flip : w i = !(z i) := by cases a : z i <;> cases b : w i <;> simp_all
    rw [ite_eq_left e, ite_eq_left e, kernel, ← mul_prod_erase _ _ (mem_univ i), flip, factor]
    ring
  · rw [ite_eq_right e, ite_eq_right e]; ring

#check scatter_norm
#print axioms scatter_norm
#check scatter_cross
#print axioms scatter_cross
end PartialComposition.Weighted.Rotation
