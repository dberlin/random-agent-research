module

public import RankPivot
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Matrix Finset

variable {X Y J I F : Type*} [Field F]

/-- Width certificates suffice for all rectangular restrictions, including
restrictions with repeated rows or columns. -/
theorem Outer.factor {M : X → Y → F} {n : ℕ} (h : Outer M n) :
    ∃ (J : Type) (_ : Fintype J) (A : Matrix X J F) (B : Matrix J Y F),
      Fintype.card J ≤ n ∧ ∀ i j, M i j = (A*B) i j := by
  induction h with
  | zero => exact ⟨Empty,inferInstance,0,0,by simp,fun _ _ => by simp⟩
  | term u v =>
    exact ⟨Unit,inferInstance,Matrix.of (fun i _ => u i),Matrix.of (fun _ j => v j),
      by simp,fun _ _ => by simp [Matrix.mul_apply]⟩
  | add _ _ ih ig =>
    obtain ⟨U,instU,A,B,hu,e⟩ := ih
    obtain ⟨V,instV,C,D,hv,g⟩ := ig
    refine ⟨U ⊕ V,inferInstance,fromCols A C,fromRows B D,?_,?_⟩
    · rw [Fintype.card_sum]; exact Nat.add_le_add hu hv
    · intro i j; rw [Pi.add_apply,Pi.add_apply,e,g,fromCols_mul_fromRows,Matrix.add_apply]
  | mono _ le ih =>
    obtain ⟨U,instU,A,B,hu,e⟩ := ih
    exact ⟨U,instU,A,B,hu.trans le,e⟩

theorem Rectangle.rank_le {M : X → Y → F} {n : ℕ} {U : Set X} {V : Set Y}
    (h : Rectangle M U V n) [Fintype J] (u : I → X) (v : J → Y)
    (hu : ∀ i, u i ∈ U) (hv : ∀ j, v j ∈ V) : (Matrix.of fun i j => M (u i) (v j)).rank ≤ n := by
  obtain ⟨N,hn,e⟩ := h
  obtain ⟨L,instL,A,B,hl,eq⟩ := hn.factor
  have factor : (Matrix.of fun i j => M (u i) (v j)) = A.submatrix u id * B.submatrix id v := by
    ext i j
    rw [Matrix.of_apply,← e _ (hu i) _ (hv j),eq]
    rfl
  rw [factor]
  exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans hl)

namespace Minors

variable [Fintype I] [DecidableEq I] [Fintype J]

/-- A row expansion of the determinant of a product; repeated rows need
not be filtered since their determinants already vanish. -/
theorem select_rows (A : Matrix I J F) (B : Matrix J I F) (h : (A * B).det ≠ 0) :
    ∃ u : I → J, (B.submatrix u id).det ≠ 0 := by
  have expansion : (A * B)ᵀ.det =
      ∑ u : I → J, (∏ i, A i (u i)) * (B.submatrix u id)ᵀ.det := by
    simp only [Matrix.det_apply',Matrix.transpose_apply,Matrix.mul_apply,Fintype.prod_sum,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro σ _
    simp only [prod_mul_distrib,Matrix.submatrix_apply,id_eq]
    ring
  by_contra! bad
  apply h
  rw [← det_transpose,expansion]
  exact sum_eq_zero fun u _ => by rw [det_transpose,bad,mul_zero]

/-- Every selection of columns in a nonsingular minor still has a nonsingular
square restriction. Only rows from the original minor are used. -/
theorem keep_columns [DecidableEq J] (M : Matrix J J F) (hm : M.det ≠ 0)
    (v : I → J) (hv : Function.Injective v) : ∃ u : I → J, (M.submatrix u v).det ≠ 0 := by
  have prod : (M⁻¹).submatrix v id * M.submatrix id v = (1 : Matrix I I F) := by
    ext i j
    change (M⁻¹ * M) (v i) (v j) = _
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hm)]
    simp [Matrix.one_apply,hv.eq_iff]
  obtain ⟨u,hu⟩ := select_rows ((M⁻¹).submatrix v id) (M.submatrix id v)
    (by rw [prod,det_one]; exact one_ne_zero)
  exact ⟨u,hu⟩

/-- Retained rows are independent on the whole surviving column minor. -/
theorem keep_rows [DecidableEq J] (M : Matrix J J F) (hm : M.det ≠ 0)
    (u : I → J) (hu : Function.Injective u) :
    Fintype.card I ≤ (M.submatrix u id).rank := by
  have prod : M.submatrix u id * (M⁻¹).submatrix id u = (1 : Matrix I I F) := by
    ext i j
    change (M * M⁻¹) (u i) (u j) = _
    rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm)]
    simp [Matrix.one_apply,hu.eq_iff]
  have bound := rank_mul_le_left (M.submatrix u id) ((M⁻¹).submatrix id u)
  rwa [prod,rank_one] at bound

/-- Failure of a length-`n` presentation produces an actual square minor.
The induction scales the pivot row to make its leading block the identity. -/
theorem exists_minor (M : X → Y → F) (U : Set X) (V : Set Y) (n : ℕ)
    (h : ¬ Rectangle M U V n) :
    ∃ (u : Fin (n+1) → X) (v : Fin (n+1) → Y), (∀ i, u i ∈ U) ∧ (∀ i, v i ∈ V) ∧
      (Matrix.of fun i j => M (u i) (v j)).det ≠ 0 := by
  have pivot : ∃ a ∈ U, ∃ b ∈ V, M a b ≠ 0 := by
    by_contra! hz
    exact h ⟨0,Outer.zero.mono (Nat.zero_le _),fun x hx y hy => (hz x hx y hy).symm⟩
  obtain ⟨a,ha,b,hb,ne⟩ := pivot
  induction n generalizing M a b with
  | zero =>
    exact ⟨fun _ => a,fun _ => b,fun _ => ha,fun _ => hb,by simpa [Matrix.det_fin_one] using ne⟩
  | succ n ih =>
    let D (x : X) (y : Y) := M x y - M x b * (M a y / M a b)
    have hd : ¬ Rectangle D U V n := by
      rintro ⟨N,hn,e⟩
      apply h
      refine ⟨_,hn.add (Outer.term (fun x => M x b) (fun y => M a y / M a b)),?_⟩
      intro x hx y hy
      simp only [Pi.add_apply,e x hx y hy,D,sub_add_cancel]
    have pd : ∃ x ∈ U, ∃ y ∈ V, D x y ≠ 0 := by
      by_contra! hz
      exact hd ⟨0,Outer.zero.mono (Nat.zero_le _),fun x hx y hy => (hz x hx y hy).symm⟩
    obtain ⟨x,hx,y,hy,hxy⟩ := pd
    obtain ⟨u,v,hu,hv,hdet⟩ := ih D hd x hx y hy hxy
    let L := Unit ⊕ Fin (n+1)
    let e : Fin (n+1+1) ≃ L := (Fintype.equivFinOfCardEq (α := L) (by simp [L]; omega)).symm
    let u' := Sum.elim (fun _ : Unit => a) u
    let v' := Sum.elim (fun _ : Unit => b) v
    let N : Matrix L L F := Matrix.of fun i j => M (u' i) (v' j)
    refine ⟨u' ∘ e,v' ∘ e,fun i => ?_,fun j => ?_,?_⟩
    · change u' (e i) ∈ U
      cases e i with
      | inl => exact ha
      | inr t => exact hu t
    · change v' (e j) ∈ V
      cases e j with
      | inl => exact hb
      | inr t => exact hv t
    · change (N.submatrix e e).det ≠ 0
      rw [det_submatrix_equiv_self]
      let w := Sum.elim (fun _ : Unit => (M a b)⁻¹) (fun _ : Fin (n+1) => (1 : F))
      let B : Matrix Unit (Fin (n+1)) F := Matrix.of fun _ j => M a (v j) / M a b
      let C : Matrix (Fin (n+1)) Unit F := Matrix.of fun i _ => M (u i) b
      let A : Matrix (Fin (n+1)) (Fin (n+1)) F := Matrix.of fun i j => M (u i) (v j)
      have norm : Matrix.diagonal w * N = Matrix.fromBlocks 1 B C A := by
        ext i j
        rw [Matrix.diagonal_mul]
        cases i <;> cases j <;> simp [w,N,u',v',A,B,C,ne,div_eq_mul_inv,mul_comm]
      have eq : A - C * B = Matrix.of fun i j => D (u i) (v j) := by
        ext i j; simp [A,B,C,D,Matrix.mul_apply]
      intro hz
      apply hdet
      rw [← eq,← Matrix.det_fromBlocks_one₁₁,← norm,det_mul,hz,mul_zero]

end Minors
end PartitionRank
end
