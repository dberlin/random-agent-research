module
public import HalfSeed
import all RailIteration

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset Unbounded
open scoped Classical
noncomputable section

/-- Iterating the rail construction replaces each seed wire by a block AND.
    Each packed coordinate reads just one bit of one block. -/
theorem packed_rails {N : ℕ} (large : 16 ≤ depth N) (v : Valid N) (t : ℕ) (l : List ℕ)
    (fit : Fits N (l ++ [t])) (chain : (l ++ [t]).IsChain (fun a b => 2*b+1 ≤ 3*a))
    (f : Promise (Cube (Group N × Bool))) (start : Rails v [t] f) :
    ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (g : Promise (Cube A))
      (r : Rails v (l ++ [t]) g) (pack : ((Group N × Bool) → B → Bool) → Cube A),
      Fintype.card A = 2 * groups N ^ (l ++ [t]).length ∧
      Fintype.card B = groups N ^ l.length ∧
      (∀ a, ∃ i b, ∀ x, pack x a = x i b) ∧
      (∀ x, g (pack x) = f (fun i => decide (∀ b, x i b = true))) ∧
      ∀ i, InRows N 2 (l ++ [t]) (r.wire i) := by
  induction l with
  | nil =>
    refine ⟨_,Unit,inferInstance,inferInstance,f,start,fun x i => x i (),?_,?_,
      fun i => ⟨i,(),fun _ => rfl⟩,?_,?_⟩
    · simp [Group,mul_comm]
    · simp
    · intro x
      apply congrArg f
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [decide_eq_true_eq]
      exact ⟨fun h _ => h,fun h => h ()⟩
    · intro i
      let e := flatten N t (weight (bits N) [])
      let a := (⟨start.wire i, start.bound i⟩ : Fin (weight (bits N) [] * (groups N * alphabet t)))
      obtain ⟨⟨⟨s,⟨⟩⟩,j,z⟩,h⟩ := e.surjective a
      exact ⟨s,j,z,by have hs := s.isLt; simp [weight] at hs ⊢; omega,
        congrArg Fin.val h.symm⟩
  | cons u l ih =>
    rw [List.cons_append] at fit chain ⊢
    obtain ⟨A,B,instA,instB,g,r,pack,size,width,coord,value,_⟩ := ih fit.tail.1 chain.tail
    have cap : 2 * groups N ^ (l ++ [t]).length ≤ weight (bits N) (l ++ [t]) := by
      cases l with
      | nil => exact double_slots N t []
      | cons w ws => exact double_slots N w (ws ++ [t])
    obtain ⟨next,packed⟩ := r.step_slots (t:=u) (label_room large fit.tail.1 chain.tail)
      (size.le.trans cap)
    let lift (x : (Group N × Bool) → B × Group N → Bool) : Cube (A × Group N) :=
      fun p => pack (fun i b => x i (b,p.2)) p.1
    refine ⟨_,B × Group N,inferInstance,inferInstance,_,next,lift,?_,?_,?_,?_,?_⟩
    · rw [List.length_cons,pow_succ,Fintype.card_prod,size,Fintype.card_fin,mul_assoc]
    · rw [List.length_cons,pow_succ,Fintype.card_prod,width,Fintype.card_fin]
    · rintro ⟨a,j⟩
      obtain ⟨i,b,h⟩ := coord a
      exact ⟨i,(b,j),fun x => h (fun k c => x k (c,j))⟩
    · intro x
      let y := fun i b => decide (∀ j, x i (b,j) = true)
      calc
        andLift (Group N) g (lift x) = g (pack y) := by
          apply congrArg g
          funext a
          obtain ⟨i,b,h⟩ := coord a
          simp [lift,h,y]
        _ = f (fun i => decide (∀ b, y i b = true)) := value y
        _ = _ := by
          apply congrArg f
          funext i
          simp [y,Prod.forall]
    · intro i
      obtain ⟨s,j,z,hs,h⟩ := packed i
      exact ⟨s,j,z,hs.trans_le size.le,h⟩

#check packed_rails
#print axioms packed_rails
end
end PartialComposition.Secret.Linear.ParityPrice
