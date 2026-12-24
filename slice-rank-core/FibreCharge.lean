module

public import ProbeBasis

@[expose] public section
noncomputable section
namespace SliceCore.Block
open Classical Module

variable {F X Y : Type} [Field F] [Fintype X] [Fintype Y]

private theorem fibre_collect {n : ℕ} (M : Matrix X Y F) (A : Fin n → X → Y → F) :
    (∑ x, ∑ y, M x y * ∑ i, A i x y) = ∑ i, ∑ x, ∑ y, M x y * A i x y := by
  simp_rw [Finset.mul_sum]
  conv_lhs =>
    enter [2, x]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private theorem fibre_scalar (M : Matrix X Y F) (A : X → Y → F) (c : F) :
    (∑ x, ∑ y, M x y * (A x y * c)) = (∑ x, ∑ y, M x y * A x y) * c := by
  simp only [Finset.sum_mul, mul_assoc]

private theorem fibre_side (M : Matrix X Y F) (a : X → F) (v : Y → F) :
    (∑ x, ∑ y, M x y * (a x * v y)) = ∑ x, a x * M.mulVecLin v x := by
  change _ = ∑ x, a x * ∑ y, M x y * v y
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    mul_left_comm _ _ _

private theorem fibre_other_side (M : Matrix X Y F) (b : Y → F) (w : X → F) :
    (∑ x, ∑ y, M x y * (b y * w x)) = ∑ y, b y * M.transpose.mulVecLin w y := by
  rw [Finset.sum_comm]
  exact fibre_side M.transpose b w

/-- If contracting the generated tensors with `M` fills a scalar fibre, each
mixed generator costs at most `M.rank`, and each full generator costs one. -/
theorem fibre_charge (M : Matrix X Y F) (z d h₁ h₂ g : ℕ)
    (P : Fin d → X → Y → F) (Q : Fin h₁ → X → Fin z → F)
    (R : Fin h₂ → Y → Fin z → F) (S : Fin g → X → Y → Fin z → F)
    (kill : ∀ i, (∑ x, ∑ y, M x y * P i x y) = 0)
    (cover : ∀ f : Fin z → F, ∃ (u : Fin d → Fin z → F) (v : Fin h₁ → Y → F)
        (w : Fin h₂ → X → F) (c : Fin g → F), ∀ k,
      f k = ∑ x, ∑ y, M x y * ((∑ i, P i x y * u i k) + (∑ i, Q i x k * v i y) +
        (∑ i, R i y k * w i x) + ∑ i, S i x y k * c i)) :
    z ≤ (h₁ + h₂) * M.rank + g := by
  let U := LinearMap.range M.mulVecLin
  let V := LinearMap.range M.transpose.mulVecLin
  let A (i : Fin g) (k : Fin z) := ∑ x, ∑ y, M x y * S i x y k
  let D : ((Fin h₁ → U) × (Fin h₂ → V) × (Fin g → F)) →ₗ[F] (Fin z → F) :=
    { toFun := fun a k =>
        (∑ i, ∑ x, Q i x k * (a.1 i).val x) +
        (∑ i, ∑ y, R i y k * (a.2.1 i).val y) + ∑ i, A i k * a.2.2 i
      map_add' := by
        intro a b
        funext k
        simp [mul_add, Finset.sum_add_distrib]
        ac_rfl
      map_smul' := by
        intro r a
        funext k
        simp [smul_eq_mul, mul_add, Finset.mul_sum, mul_left_comm r] }
  have onto : Function.Surjective D := by
    intro f
    obtain ⟨u, v, w, c, hf⟩ := cover f
    refine ⟨(fun i => M.mulVecLin.rangeRestrict (v i),
      fun i => M.transpose.mulVecLin.rangeRestrict (w i), c), ?_⟩
    funext k
    rw [hf k]
    simp only [mul_add, Finset.sum_add_distrib]
    rw [fibre_collect M (fun i x y => P i x y * u i k),
      fibre_collect M (fun i x y => Q i x k * v i y),
      fibre_collect M (fun i x y => R i y k * w i x),
      fibre_collect M (fun i x y => S i x y k * c i)]
    simp only [fibre_scalar, kill, zero_mul, Finset.sum_const_zero, zero_add,
      fibre_side, fibre_other_side]
    rfl
  have dim := LinearMap.finrank_le_finrank_of_surjective onto
  have du : finrank F U = M.rank := rfl
  have dv : finrank F V = M.rank := M.rank_transpose
  simp only [finrank_prod, finrank_pi, finrank_pi_fintype, du, dv, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul] at dim
  rwa [add_mul, add_assoc]

#check fibre_charge
#print axioms fibre_charge
end SliceCore.Block
