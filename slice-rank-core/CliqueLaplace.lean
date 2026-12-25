module

public import CliqueExterior

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Finset Module Submodule MvPolynomial
variable {k : Type} [Field k] {n t : ℕ}
local notation "P" => MvPolynomial (Fin t × Fin n) k

def minor (k : Type) [Field k] (s : Level n t) : MvPolynomial (Fin t × Fin n) k :=
  (Matrix.of fun i j : Fin t => (X (i,slot s j) : MvPolynomial (Fin t × Fin n) k)).det

def laplace (k : Type) [Field k] (s : Level n (t+1)) (j : Fin n) :
    MvPolynomial (Fin t × Fin n) k :=
  ∑ i : Fin (t+1), if j = slot s i then (-1)^i.val * minor k (face s i) else 0

private def select (s : Level n t) : P →+* k :=
  eval fun p => if slot s p.1 = p.2 then 1 else 0

private theorem select_minor (s u : Level n t) : select s (minor k u) = if u = s then 1 else 0 := by
  rw [minor,RingHom.map_det,RingHom.mapMatrix_apply]
  split
  · next h =>
      subst u
      suffices (Matrix.of fun i j : Fin t => (X (i,slot s j) : P)).map (select (k := k) s) = 1 by
        rw [this,Matrix.det_one]
      ext i j
      simp [select, Matrix.one_apply]
  next ne =>
    have sub : ¬ u.val ⊆ s.val := fun h => ne (Subtype.ext (eq_of_subset_of_card_le h
      (by rw [level_card,level_card])))
    obtain ⟨j,hj⟩ := sdiff_nonempty.mpr sub
    obtain ⟨i,hi⟩ := slot_onto u (mem_sdiff.mp hj).1
    apply Matrix.det_eq_zero_of_column_eq_zero i
    intro a
    have neq := ne_of_mem_of_not_mem (slot_mem s a) (mem_sdiff.mp hj).2
    simp [select,hi,neq]

theorem minor_li (k : Type) [Field k] (n t : ℕ) :
    LinearIndependent k (minor k : Level n t → MvPolynomial (Fin t × Fin n) k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h := congrArg (select (k := k) i) hc
  simpa [map_sum, smul_eq_C_mul, select_minor, mul_ite, show ∀ x : k, select i (C x) = x from
    fun _ => eval_C _] using h

/-- Expansion of a determinant with two identical rows. -/
theorem laplace_zero (s : Level n (t+1)) (a : Fin t) :
    ∑ j, X (a,j) * laplace k s j = 0 := by
  let row : Fin (t+1) → Fin t := Fin.cons a id
  let M : Matrix (Fin (t+1)) (Fin (t+1)) P := Matrix.of fun i j => X (row i,slot s j)
  have zero : M.det = 0 := Matrix.det_zero_of_row_eq a.succ_ne_zero (by
    funext j; simp [M,row])
  have del (i : Fin (t+1)) : (M.submatrix Fin.succ i.succAbove).det = minor k (face s i) := by
    unfold minor
    congr 1
    ext l j
    simp [M,row,slot_face]
  rw [Matrix.det_succ_row_zero] at zero
  simp only [laplace,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Eq.trans _ zero
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [del]
  simp only [mul_ite,mul_zero,Fintype.sum_ite_eq',M,Matrix.of_apply,row,Fin.cons_zero]
  ac_rfl

theorem laplace_li (k : Type) [Field k] (n t : ℕ) :
    LinearIndependent k (laplace k : Level n (t+1) → Fin n → MvPolynomial (Fin t × Fin n) k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  let j := slot s 0
  let f := face s 0
  have sel (u : Level n (t+1)) : select f (laplace k u j) = if u = s then 1 else 0 := by
    by_cases h : u = s
    · subst u
      simp [laplace,j,f,select_minor]
    rw [ite_eq_right h,laplace,map_sum]
    apply Finset.sum_eq_zero
    intro i _
    split
    · next eq =>
        have ne : face u i ≠ f := by
          intro same
          apply h
          apply Subtype.ext
          have d := congrArg Subtype.val same
          change u.val.erase (slot u i) = s.val.erase j at d
          rw [← eq] at d
          exact (insert_erase (show j ∈ u.val by rw [eq]; exact slot_mem _ _)).symm.trans
            ((congrArg (insert j) d).trans (insert_erase (slot_mem s 0)))
        rw [map_mul,select_minor,ite_eq_right ne,mul_zero]
    exact map_zero _
  have h := congrArg (select (k := k) f) (congrFun hc j)
  simpa [Finset.sum_apply, smul_eq_C_mul, sel, mul_ite, show ∀ x : k, select f (C x) = x from
    fun _ => eval_C _] using h

private theorem wedge_entry (s : Level n (t+1)) (j : Fin n) :
    (∑ u, (wedge k n t j) s u • minor k u) = laplace k s j := by
  simp only [wedge, Matrix.of_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : j = slot s i
  · simp [h,ite_smul,smul_eq_C_mul]
  simp [h]

/-- The vector of maximal minors kills all `t` generic columns, even
when the ground field is finite or has characteristic two. -/
theorem wedge_failure (k : Type) [Field k] (ht : t ≤ n) : genericFailure (wedge k n t) t := by
  let R := MvPolynomial (Fin t × Fin n) k
  let F := fractions k (Fin t × Fin n)
  let m := algebraMap R F
  let A := variableTests (wedge k n t) t
  have zero : A.mulVec (minor k) = 0 := by
    funext p
    simp only [A,variableTests,Matrix.mulVec,dotProduct,Matrix.of_apply,Finset.sum_mul,
      Pi.zero_apply]
    rw [Finset.sum_comm, ← laplace_zero (k := k) p.2 p.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← wedge_entry]
    simp only [smul_eq_C_mul, Finset.mul_sum, mul_assoc]
  refine ⟨m ∘ minor k,?_,?_⟩
  · intro eq
    obtain ⟨s⟩ := Fintype.card_pos_iff.mp ((level_size n t).symm ▸ Nat.choose_pos ht :
      0 < Fintype.card (Level n t))
    exact (minor_li k n t).ne_zero s (IsFractionRing.injective R F
      ((congrFun eq s).trans (map_zero m).symm))
  funext p
  change (A.map m).mulVec (m ∘ minor k) p = 0
  rw [← m.map_mulVec,zero,Pi.zero_apply,map_zero]

#check minor_li
#print axioms minor_li
#check laplace_zero
#print axioms laplace_zero
#check laplace_li
#print axioms laplace_li
#check wedge_failure
#print axioms wedge_failure
end SliceCore.Block.JointKernel.Clique
