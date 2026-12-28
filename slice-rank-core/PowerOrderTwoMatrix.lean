module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Order.Lattice.Nat

/-! A matrix with entries prescribed off the equal-label positions. A maximal
nonsingular disjoint minor determines a rank factorization except on two strips. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power.OrderTwo
open Classical Finset

variable {X Y L F : Type} [Field F]

private theorem interpolate (M : Matrix X Y F) (f : X → L) (g : Y → L)
    {J : Type} [Fintype J] [DecidableEq J] (r : J → X) (c : J → Y)
    (sep : ∀ i j, f (r i) ≠ g (c j)) (nz : (M.submatrix r c).det ≠ 0)
    (maximal : ∀ (u : J ⊕ Unit → X) (v : J ⊕ Unit → Y),
      (∀ i j, f (u i) ≠ g (v j)) → (M.submatrix u v).det = 0) :
    ∃ P : X → J → F, ∀ x y, f x ≠ g y → (∀ j, f x ≠ g (c j)) → (∀ i, f (r i) ≠ g y) →
      (∑ i, P x i * M (r i) y) = M x y := by
  let A := M.submatrix r c
  let _ : Invertible A := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr nz)
  refine ⟨M.submatrix id c * ⅟A, ?_⟩
  intro x y hxy hx hy
  let u := Sum.elim r (fun _ : Unit => x)
  let v := Sum.elim c (fun _ : Unit => y)
  have zero := maximal u v (by
    rintro (i|i) (j|j)
    · exact sep i j
    · exact hy i
    · exact hx j
    · exact hxy)
  let B := M.submatrix r (fun _ : Unit => y)
  let C := M.submatrix (fun _ : Unit => x) c
  let D := M.submatrix (fun _ : Unit => x) (fun _ : Unit => y)
  have block : M.submatrix u v = Matrix.fromBlocks A B C D := by
    ext i j
    cases i <;> cases j <;> rfl
  rw [block, Matrix.det_fromBlocks₁₁, Matrix.det_eq_elem_of_subsingleton _ (),
    Matrix.sub_apply] at zero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left nz)).symm

private theorem strip_size [Fintype X] {J : Type} [Fintype J] (f : X → L)
    (hf : Function.Injective f) (v : J → L) :
    #{x | ∃ i, f x = v i} ≤ Fintype.card J := by
  rw [← card_image_of_injective _ hf]
  refine (card_le_card (t := univ.image v) ?_).trans (card_image_le.trans_eq card_univ)
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp h
  obtain ⟨i,hi⟩ := (mem_filter.mp hx).2
  exact mem_image.mpr ⟨i,mem_univ _,hi.symm⟩

private theorem strip_sum {Z : Type} (S : Finset Z) (z : Z) (p : Z → F) :
    (∑ i : S, (if i.val = z then 1 else 0 : F) * p i.val) = if z ∈ S then p z else 0 := by
  rw [sum_coe_sort S (fun i => (if i = z then 1 else 0 : F) * p i)]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq']

/-- A bound on all nonsingular disjoint minors gives a single factorization
agreeing with every prescribed entry, including for rectangular and empty sides. -/
theorem matrix_completion [Fintype X] [Fintype Y] (M : Matrix X Y F) (f : X → L) (g : Y → L)
    (hf : Function.Injective f) (hg : Function.Injective g) (b : ℕ)
    (bound : ∀ (J : Type) [Fintype J] [DecidableEq J] (r : J → X) (c : J → Y),
      (∀ i j, f (r i) ≠ g (c j)) → (M.submatrix r c).det ≠ 0 → Fintype.card J ≤ b) :
    ∃ (K : Type) (_ : Fintype K) (P : X → K → F) (Q : K → Y → F),
      Fintype.card K ≤ 3 * b ∧ ∀ x y, f x ≠ g y → (∑ i, P x i * Q i y) = M x y := by
  let sizes : Set ℕ := {n | ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J)
    (r : J → X) (c : J → Y), Fintype.card J = n ∧ (∀ i j, f (r i) ≠ g (c j)) ∧
      (M.submatrix r c).det ≠ 0}
  have ne : sizes.Nonempty :=
    ⟨_,Empty,inferInstance,inferInstance,Empty.elim,Empty.elim,rfl,fun i => i.elim,
      by rw [Matrix.det_isEmpty]; exact one_ne_zero⟩
  have ub : BddAbove sizes := by
    refine ⟨b,?_⟩
    rintro _ ⟨J,_,_,r,c,rfl,sep,nz⟩
    exact bound J r c sep nz
  obtain ⟨J,_,_,r,c,size,sep,nz⟩ := Nat.sSup_mem ne ub
  have maximal (u : J ⊕ Unit → X) (v : J ⊕ Unit → Y) (h : ∀ i j, f (u i) ≠ g (v j)) :
      (M.submatrix u v).det = 0 := by
    by_contra nz'
    have le : Fintype.card (J ⊕ Unit) ≤ sSup sizes :=
      le_csSup ub ⟨_,inferInstance,inferInstance,u,v,rfl,h,nz'⟩
    rw [Fintype.card_sum, Fintype.card_unit, size] at le
    exact (Nat.not_succ_le_self _) le
  obtain ⟨p,hp⟩ := interpolate M f g r c sep nz maximal
  let R := univ.filter fun x => ∃ i, f x = g (c i)
  let C := univ.filter fun y => ∃ i, g y = f (r i)
  let K := J ⊕ (↥R ⊕ ↥C)
  let P (x : X) : K → F := Sum.elim (fun i => if x ∈ R then 0 else p x i)
    (Sum.elim (fun i : R => if i.val = x then 1 else 0)
      (fun j : C => if x ∈ R then 0 else M x j.val))
  let Q : K → Y → F := Sum.elim (fun i y => if y ∈ C then 0 else M (r i) y)
    (Sum.elim (fun i : R => M i.val) (fun j : C => fun y => if j.val = y then 1 else 0))
  refine ⟨K,inferInstance,P,Q,?_,?_⟩
  · have hr : R.card ≤ Fintype.card J := strip_size f hf (fun i => g (c i))
    have hc : C.card ≤ Fintype.card J := strip_size g hg (fun i => f (r i))
    have hb := bound J r c sep nz
    simp only [K,Fintype.card_sum,Fintype.card_coe]
    omega
  intro x y hxy
  have row := strip_sum R x (fun z => M z y)
  have col := strip_sum C y (fun z => if x ∈ R then 0 else M x z)
  simp only [K,P,Q,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [row, sum_congr (s₁ := (univ : Finset ↥C)) rfl (fun j _ =>
    mul_comm (if x ∈ R then 0 else M x j.val) (if j.val = y then 1 else 0)), col]
  by_cases hx : x ∈ R
  · simp [hx]
  by_cases hy : y ∈ C
  · simp [hx,hy]
  have hrow (j : J) : f x ≠ g (c j) := fun e => hx (mem_filter.mpr ⟨mem_univ _,j,e⟩)
  have hcol (i : J) : f (r i) ≠ g y := fun e => hy (mem_filter.mpr ⟨mem_univ _,i,e.symm⟩)
  simpa [hx,hy] using hp x y hxy hrow hcol

#check matrix_completion
#print axioms matrix_completion
end SliceCore.TensorTransport.Power.OrderTwo
