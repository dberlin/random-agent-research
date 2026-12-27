module

public import MultiAnchorBlock

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {I W V : Type} [Fintype I] {F : Type*} [Field F] {n : I → ℕ} {a b c d : ℕ}

def glue (T : Tensor n W F) (U : Tensor n V F) : Tensor n (W ⊕ V) F :=
  fun p => fromBlocks (T p) 0 0 (U p)

theorem Presents.glue {T : Tensor n W F} {U : Tensor n V F} {R : Cell n → Prop}
    (h : Presents T R a) (g : Presents U R b) : Presents (Multi.glue T U) R (a+b) := by
  obtain ⟨x,e⟩ := h
  obtain ⟨y,f⟩ := g
  let l (j : Fin a) : Term n (W ⊕ V) F :=
    ⟨(x j).a,(x j).b,Sum.elim (x j).c 0,Sum.elim (x j).d 0⟩
  let r (j : Fin b) : Term n (W ⊕ V) F :=
    ⟨(y j).a,(y j).b,Sum.elim 0 (y j).c,Sum.elim 0 (y j).d⟩
  rw [show a+b = Fintype.card (Fin a ⊕ Fin b) by simp]
  apply Presents.of_index (Sum.elim l r)
  intro p hp u v
  cases u <;> cases v <;> simp [Multi.glue,Fintype.sum_sum_type,e p hp,f p hp,Term.eval,l,r]

theorem Block.add (h : Block F n a b) (g : Block F n c d) : Block F n (a+c) (b+d) := by
  obtain ⟨W,J,fW,dW,fJ,dJ,T,pos,w,j,one,box,price,D,inv⟩ := h
  obtain ⟨V,K,fV,dV,fK,dK,U,q,v,k,one',box',price',E,inv'⟩ := g
  let z : J ⊕ K → Row n × (W ⊕ V) := Sum.elim (fun x => ((pos x).1,.inl (pos x).2))
    (fun x => ((q x).1,.inr (q x).2))
  refine ⟨W ⊕ V,J ⊕ K,inferInstance,inferInstance,inferInstance,inferInstance,glue T U,z,
    by simp [w,v],by simp [j,k,mul_add],by simp [glue,one,one',fromBlocks_one],?_,
    price.glue price',fromBlocks D 0 0 E,?_⟩
  · exact (boxes_iff _).mpr fun t => ((boxes_iff _).mp box t).glue ((boxes_iff _).mp box' t)
  · have eq : minor z (glue T U) = fromBlocks (minor pos T) 0 0 (minor q U) := by
      ext i j; cases i <;> cases j <;> simp [minor_entry,z,glue]
    rw [eq,fromBlocks_multiply]; simp [inv,inv',fromBlocks_one]

theorem Block.empty (F : Type*) [Field F] (n : I → ℕ) : Block F n 0 0 := by
  let T : Tensor n Empty F := 0
  have price : Presents T clear 0 := ⟨Fin.elim0,by intro p _ u; exact u.elim⟩
  exact ⟨Empty,Empty,inferInstance,inferInstance,inferInstance,inferInstance,T,Empty.elim,
    by simp,by simp,Subsingleton.elim _ _,price.boxes,price,0,Subsingleton.elim _ _⟩

theorem Block.scalar (F : Type*) [Field F] (n : I → ℕ) : Block F n 1 1 := by
  let T : Tensor n Unit F := fun _ => 1
  let z : (I → Bool) → Row n × Unit := fun t => (fun i => .inr (t i),())
  have price : Presents T clear 1 := by
    refine ⟨fun _ => ⟨fun _ _ => 1,fun _ _ => 1,fun _ => 1,fun _ => 1⟩,?_⟩
    intro p _ u v; simp [T,Term.eval,Subsingleton.elim u v]
  refine ⟨Unit,I → Bool,inferInstance,inferInstance,inferInstance,inferInstance,T,z,by simp,
    by simp,rfl,price.boxes,price,tensor (fun _ => -skew),?_⟩
  have eq : minor z T = tensor (fun _ : I => (skew : Matrix Bool Bool F)) := by
    ext x y; rw [minor_entry]
    have e := distribute (R := F) (fun _ _ _ => 1) (z x).1 (z y).1
    simp only [T,Matrix.one_apply_eq,z,mul_one,prod_const_one] at e ⊢
    rw [e]; unfold tensor; rw [of_apply]
    apply prod_congr rfl; intro i _
    cases hx : x i <;> cases hy : y i <;> simp [Fintype.sum_option,kernel,pick,tag,skew]
  rw [eq,tensor_mul]; simp only [skew_square]; exact tensor_one

end Anchor.Multi
end
