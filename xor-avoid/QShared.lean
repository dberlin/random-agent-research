module
public import QWires
@[expose] public section
namespace MissingWord.Quantum.Block
open Matrix Function Finset
open scoped Classical
noncomputable section
variable {X I J U : Type} [Fintype I] [Fintype J] [Fintype U] {c m : ℕ}

def Shared (c : ℕ) (v : Stream X I) := Paths c (fun _ _ => id) (fun _ _ => id) v

def keep (f : I → U) : I ↪ U × I := ⟨fun i => (f i,i),fun _ _ h => congrArg Prod.snd h⟩

def scale (I : Type) [Fintype I] := (Real.sqrt (Fintype.card I))⁻¹

theorem scale_sq (I : Type) [Fintype I] : (scale I)^2 = (Fintype.card I:ℝ)⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity)]

def expandBy (e : J ↪ Wire m) : Amp (Wire m × I × J) I :=
  Matrix.of fun u i => if u.1=e u.2.2 ∧ u.2.1=i then (scale J:ℂ) else 0

omit [Fintype I] in
theorem iso_of_columns (L : Amp J I) (h : ∀ i j, (∑ k, star (L k i)*L k j)=if i=j then 1 else 0) :
    Isometry L := by
  ext i j; rw [Matrix.one_apply,Matrix.mul_apply]; exact h i j

theorem expand_iso [Nonempty J] (e : J ↪ Wire m) : Isometry (expandBy (I:=I) e) := by
  ext i j
  have p : (Fintype.card J:ℂ) * ((scale J:ℂ)*(scale J:ℂ))=1 := by
    rw [← Complex.ofReal_mul,← sq,scale_sq,Complex.ofReal_inv,Complex.ofReal_natCast,mul_inv_cancel₀ (by exact_mod_cast (Fintype.card_pos (α:=J)).ne')]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,conjTranspose_apply,expandBy,of_apply]
  rw [Matrix.one_apply]; by_cases h : i=j
  · subst j; rw [ite_eq_left rfl,sum_comm]
    have q (a : Prop) [Decidable a] (u : ℂ) : star (if a then u else 0)*(if a then u else 0)=
        if a then star u*u else 0 := by split <;> simp
    simp only [q,ite_and,show star (scale J:ℂ)=(scale J:ℂ) by simp]
    conv_lhs => enter [2,k]; rw [sum_comm]
    simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
    rw [sum_eq_single i]; simp [p]
    · intro k _ ne; simp [ne]
    · simp
  · rw [ite_eq_right h]; apply sum_eq_zero; intro r _; apply sum_eq_zero; intro k _; apply sum_eq_zero; intro t _
    split_ifs with a b <;> simp_all

omit [Fintype U] in
theorem expand_terms (e : J ↪ Wire m) (v : I → ℝ) :
    expandBy e * terms id id v = terms (fun i : I × J => (e i.2,i)) Prod.fst (fun i => v i.1*scale J) := by
  ext ⟨t,i,j⟩ k
  simp only [terms,Matrix.mul_sum,Matrix.sum_apply,Fintype.sum_prod_type,id_eq]
  rw [sum_eq_single k]
  · rw [mul_single_apply_same,sum_eq_single k]
    · rw [sum_eq_single j]
      · simp [single_apply,expandBy,mul_comm,eq_comm]
      · intro l _ h; simp [h]
      · simp
    · intro l _ h; apply sum_eq_zero; intro r _; simp [h]
    · simp
  · intro l _ h; exact mul_single_apply_of_ne _ _ _ _ _ (Ne.symm h) _
  · simp

namespace Shared
variable {v : Stream X I}

theorem initial (X : Type) : Shared 0 (fun _ _ : X => fun _ : Unit => 1) := by
  have e : terms id id (fun _ : Unit => 1)=vacuum := by ext i j; simp [terms,vacuum]
  unfold Shared Paths; simp only [e]; exact Reach.start X

theorem reindex (h : Shared c v) (e : J ≃ I) : Shared c (fun x y j => v x y (e j)) := by
  have z := Paths.map h (fun _ => e.symm.toEmbedding) (fun _ => e.symm.toEmbedding)
  unfold Shared Paths at *
  have g (x y : X) : terms id id (fun j => v x y (e j)) =
      terms (fun i => e.symm i) (fun i => e.symm i) (v x y) := by
    apply Fintype.sum_equiv e; intro j; simp
  simp only [g]; exact z

theorem prepare [Nonempty J] (h : Shared c v) (e : J ↪ Wire m) :
    Paths c (fun _ _ (i : I × J) => (e i.2,i)) (fun _ _ => Prod.fst)
      (fun x y i => v x y i.1*scale J) := by
  unfold Shared Paths at *
  have z := h.left (fun _ => expandBy (I:=I) e) (fun _ => expand_iso e)
  simp only [expand_terms] at z
  exact z

theorem adjoin [Nonempty J] (h : Shared c v) (e : J ↪ Wire m) :
    Shared (c+m) (fun x y (i : I × J) => v x y i.1*scale J) := by
  let w := fun (x y : X) (i : I × J) => v x y i.1*scale J
  let d : I × J ↪ Wire m × I := ⟨fun i => (e i.2,i.1),by
    intro i j p; exact Prod.ext (congrArg Prod.snd p) (e.injective (congrArg Prod.fst p))⟩
  refine Paths.drop (a:=fun _ _ => id) (b:=fun _ _ => id) (v:=w)
    (fun _ => Embedding.refl (I × J)) (fun _ => d) ?_
  exact Paths.move (a:=fun _ _ => id) (b:=fun _ _ => Prod.fst) (v:=w)
    (f:=fun _ _ i => e i.2) (h.prepare e)

omit [Fintype J] [Fintype U] in
theorem phase (h : Shared c v) (f : X → I → Wire m) (g : X → I → Wire m → Prop) :
    Shared (c+m+m) (fun x y i => if g y i (f x i) then -v x y i else v x y i) := by
  let d := fun y => diagonal (fun p : Wire m × I => if g y p.2 p.1 then (-1:ℂ) else 1)
  have good (y : X) : Isometry (d y) := by
    apply iso_of_columns; intro i j
    rw [sum_eq_single i]
    · simp only [d,diagonal_apply]; split_ifs <;> simp_all
    · intro k _ h; simp [d,h]
    · simp
  have a := Paths.map h (fun x => keep (f x)) (fun _ => Embedding.refl _)
  have b : Paths (c+m) (fun _ _ => id) (fun x _ i => (f x i,i)) v :=
    Paths.move (a:=fun _ _ => id) (f:=fun x _ => f x) a
  let w := fun (x y : X) i => if g y i (f x i) then -v x y i else v x y i
  have e (x y : X) : terms id (fun i => (f x i,i)) (v x y) * (d y)ᴴ =
      terms id (fun i => (f x i,i)) (w x y) := by
    unfold terms; rw [Matrix.sum_mul]; apply sum_congr rfl; intro i _
    ext j k; rw [show d y=diagonal _ from rfl,diagonal_conjTranspose,mul_diagonal]
    by_cases q : (f x i,i)=k
    · subst k; simp only [single_apply,w,id_eq]; split_ifs <;> simp_all
    · simp [q]
  have t := Reach.right b d good
  simp only [e] at t
  apply Paths.drop (fun x => keep (f x)) (fun _ => Embedding.refl _)
  exact Paths.returnWord (a:=fun _ _ => id) (b:=fun _ _ => id) (v:=w) (f:=fun x _ => f x) t
end Shared

#print axioms Shared.adjoin
#print axioms Shared.phase
end
end MissingWord.Quantum.Block
