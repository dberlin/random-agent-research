module

public import CliqueSharp
public import CliquePadding

@[expose] public section
namespace SliceCore.Block.JointKernel.Clique
open Module Submodule
variable {k : Type} [Field k] {t e m n : ℕ}

/-- `I` indexes independent parameters, `J` the column coordinates and `O`
the outputs. The joint kernel condition makes the matrix space have precisely
`m` dimensions, rather than just `m` nominal generators. -/
def attainable (k : Type) [Field k] (t e m : ℕ) : Prop :=
  ∃ (I J O : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype O) (A : J → Matrix O I k),
    Fintype.card I = m ∧ (∀ v, (∀ j, (A j).mulVecLin v = 0) → v = 0) ∧
    Price (fun j => (A j).mulVecLin) e ∧ genericFailure A t

private theorem wedge_attains (ht : t < n) (hm : n.choose t ≤ m)
    (pr : Price (fun j => (wedge k n t j).mulVecLin) e) : attainable k t e m := by
  let d := m - n.choose t
  let j : Fin n := ⟨0,by omega⟩
  exact ⟨Level n t ⊕ Fin d,Fin n,Level n (t+1) ⊕ Fin d,inferInstance,inferInstance,inferInstance,
    pad (wedge k n t) d, by rw [Fintype.card_sum,level_size,Fintype.card_fin,Nat.add_sub_of_le hm],
    pad_joint _ _ j (wedge_joint ht),pad_price _ _ j pr,pad_failure _ _ (wedge_failure k ht.le)⟩

/-- On `t+1` input coordinates the exterior construction has only one
output line. Faithfulness alone gives price at most `t` in this dimension. -/
private theorem common_line (k : Type) [Field k] (he : t ≤ e) :
    Price (fun j => (wedge k (t+1) t j).mulVecLin) e := by
  intro U B sub
  by_cases zero : finrank k B = 0
  · have bot := B.eq_bot_iff.mp (Submodule.finrank_eq_zero.mp zero)
    have eq : U = ⊥ := U.eq_bot_iff.mpr fun v hv => wedge_joint (Nat.lt_succ_self t) v
      (fun j => bot _ (sub j ⟨v,hv,rfl⟩))
    rw [Submodule.finrank_eq_zero.mpr eq]
    exact Nat.zero_le _
  have dim := U.finrank_le
  rw [finrank_pi,level_size,Nat.choose_succ_self_right] at dim
  omega

/-- Theorem 28, generic form. This includes sharpness at the threshold
and padding to every larger parameter dimension, over each field. -/
theorem generic_threshold (k : Type) [Field k] (ht : 0 < t) (e m : ℕ) :
    attainable k t e m ↔ (if t ≤ e then t+1 else (2*t+1).choose t) ≤ m := by
  constructor
  · rintro ⟨I,J,O,_,_,_,A,rfl,joint,price,bad⟩
    exact generic_necessary ht A joint price bad
  split
  · next he =>
      intro hm
      exact wedge_attains (Nat.lt_succ_self t) (by rwa [Nat.choose_succ_self_right])
        (common_line k he)
  intro hm
  exact wedge_attains (by omega) hm (wedge_price k t e)

/-- The same exact threshold for the failure of every ground-field choice
of `t` columns over an infinite field. -/
theorem ground_threshold (k : Type) [Field k] [Infinite k] (ht : 0 < t) (e m : ℕ) :
    (∃ (I J O : Type) (_ : Fintype I) (_ : Fintype J) (_ : Fintype O) (A : J → Matrix O I k),
      Fintype.card I = m ∧ (∀ v, (∀ j, (A j).mulVecLin v = 0) → v = 0) ∧
      Price (fun j => (A j).mulVecLin) e ∧ ∀ y : Fin t → J → k, fails (tests A y)) ↔
    (if t ≤ e then t+1 else (2*t+1).choose t) ≤ m := by
  rw [← generic_threshold k ht e m]
  constructor
  · rintro ⟨I,J,O,i,j,o,A,sz,joint,price,bad⟩
    exact ⟨I,J,O,i,j,o,A,sz,joint,price,(generic_iff_ground A).mpr bad⟩
  rintro ⟨I,J,O,i,j,o,A,sz,joint,price,bad⟩
  exact ⟨I,J,O,i,j,o,A,sz,joint,price,(generic_iff_ground A).mp bad⟩

#check generic_threshold
#print axioms generic_threshold
#check ground_threshold
#print axioms ground_threshold
end SliceCore.Block.JointKernel.Clique
