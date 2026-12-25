module
public import ExactAnd
public import RailSeed
public import RailStep
public import FixedGuard

@[expose] public section
namespace PartialComposition.Secret.Linear
open Unbounded
noncomputable section

variable {N : ℕ} {l : List ℕ}

private theorem double_slots (N t : ℕ) (l : List ℕ) :
    2 * groups N ^ (t :: l).length ≤ weight (bits N) (t :: l) := by
  rw [groups, ← pow_mul, ← pow_succ', weight_dyadic, weightBits, mul_comm (bits N)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Twice as many live variables as positions, but at least a quarter of
    the width in exact degree. The list itself is never pruned. -/
theorem rail_iteration (large : 16 ≤ depth N) (v : Valid N) (ne : l ≠ [])
    (fit : Fits N l) (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∃ (A : Type) (_ : Fintype A) (f : Promise (Cube A)) (r : Rails v l f),
      Fintype.card A = 2 * groups N ^ l.length ∧ Nonconstant f ∧
      groups N ^ l.length ≤ 4 * udeg (ordinary A) f 0 ∧ ∀ i, InRows N 2 l (r.wire i) := by
  induction l with
  | nil => contradiction
  | cons t l ih =>
    cases l with
    | nil =>
      obtain ⟨f,⟨r⟩,nf,low⟩ := rail_seed large v t
      refine ⟨_,inferInstance,f,r,?_,nf,?_,?_⟩
      · simp [Group, mul_comm]
      · have dv := dvd_trans (by decide : 4 ∣ 8) (group_bound large).2.2
        simpa using (Nat.mul_div_cancel' dv).symm.le.trans (Nat.mul_le_mul_left 4 low)
      · intro i
        let e := flatten N t (weight (bits N) [])
        let a := (⟨r.wire i, r.bound i⟩ : Fin (weight (bits N) [] * (groups N * alphabet t)))
        obtain ⟨⟨⟨s,⟨⟩⟩,j,z⟩,h⟩ := e.surjective a
        exact ⟨s,j,z,by have hs := s.isLt; simp [weight] at hs ⊢; omega,
          congrArg Fin.val h.symm⟩
    | cons u l =>
      obtain ⟨A,inst,f,r,size,nf,low,_⟩ := ih (by simp) fit.tail.1 chain.tail
      let _ : Nonempty (Group N) := ⟨⟨0,by unfold groups; positivity⟩⟩
      obtain ⟨next,packed⟩ := r.step_slots (t:=t) (label_room large fit.tail.1 chain.tail)
        (size.le.trans (double_slots N u l))
      obtain ⟨nc,deg⟩ := andLift_exact (B:=Group N) f nf
      refine ⟨_,inferInstance,_,next,?_,nc,?_,?_⟩
      · rw [List.length_cons, pow_succ, Fintype.card_prod, size, Fintype.card_fin, mul_assoc]
      · rw [List.length_cons, pow_succ, deg, Fintype.card_fin, ← mul_assoc]
        exact Nat.mul_le_mul_right _ low
      · intro i
        obtain ⟨s,j,z,hs,h⟩ := packed i
        exact ⟨s,j,z,hs.trans_le size.le,h⟩

#check rail_iteration
#print axioms rail_iteration
end
end PartialComposition.Secret.Linear
