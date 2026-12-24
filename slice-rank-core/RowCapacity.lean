module

public import CommonProbe
public import SubfieldCapacity

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical

/-- Each row has its own quotient test. A single probe preserving all diagonal
failures makes the tuples independent; its target need not be rectangular. -/
theorem row_capacity {I V F J Z : Type} [Fintype I] [Fintype V] [Nonempty V]
    [Fintype J] [Fintype Z] [Field F] [Infinite F] {A : Finset I} {t : ℕ}
    (T : J → Z → Table I V F) (dep : ∀ j z, On A (T j z))
    (c : Z → J → F) (G : Z → System A V F t)
    (diag : ∀ z w, (∑ j, c z j • T j w) ∈ (G z).space ↔ z ≠ w) :
    Fintype.card Z ≤ Fintype.card J * cost (t+1) A.card := by
  let H (z : Z) := ∑ j, c z j • T j z
  have hH (z : Z) : On A (H z) := by
    intro x y h
    simp only [H, Finset.sum_apply, Pi.smul_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg (c z j • ·) (dep j z x y h)
  have : Infinite (⊤ : Subfield F) :=
    Set.infinite_coe_iff.mpr (show ((⊤ : Subfield F) : Set F).Infinite from Set.infinite_univ)
  obtain ⟨D,_,P,size,keep,_⟩ := common_probe A t ⊤ G H hH fun z h => (diag z z).mp h rfl
  apply subfield_capacity (⊤ : Subfield F) size (fun w j => P (T j w)) (fun _ _ _ => trivial)
  intro a _ ha z
  let M := (G z).space.map P
  have eq : ∑ w, a w • P (∑ j, c z j • T j w) = 0 := by
    simp only [map_sum,map_smul,Finset.smul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ => by
      simpa only [Finset.smul_sum,smul_comm (c z j),smul_zero] using congrArg (c z j • ·) (ha j)
  have h := congrArg M.mkQ eq
  rw [map_sum,map_zero,Finset.sum_eq_single z] at h
  · rw [map_smul,smul_eq_zero] at h
    exact h.resolve_right fun zero => keep z ((Submodule.Quotient.mk_eq_zero M).mp zero)
  · intro w _ hw
    rw [map_smul,Submodule.mkQ_apply,(Submodule.Quotient.mk_eq_zero M).mpr
      (Submodule.mem_map_of_mem ((diag z w).mpr hw.symm)),smul_zero]
  · simp

#check row_capacity
#print axioms row_capacity
end SliceCore.Block
