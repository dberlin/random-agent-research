module

public import PlackettConditional
public import PlackettFace

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix MeasureTheory

lemma restrict_quad {κ τ : Type} [Fintype κ] [Fintype τ] (e : Fin 2 ⊕ τ ≃ κ)
    {P : Matrix κ κ ℝ} {R : Matrix τ τ ℝ}
    (entry : ∀ i j, P (e (.inr i)) (e (.inr j)) = R i j) (w : τ → ℝ) :
    quad P (splitPair e (0,w)) = quad R w := by
  unfold quad dotProduct
  rw [← e.sum_comp,Fintype.sum_sum_type]
  simp only [read_left,read_right,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  refine Finset.sum_congr rfl fun i _ => congrArg (w i * ·) ?_
  unfold mulVec dotProduct
  rw [← e.sum_comp,Fintype.sum_sum_type]
  simp only [read_left,read_right,Pi.zero_apply,mul_zero,Finset.sum_const_zero,zero_add,entry]

variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

theorem conditioned_face (p : Positive I A) (i j : ↥I) (ne : i ≠ j) (b : Bool) :
    test b (mixed (block I A)⁻¹ i j) = boundary b *
      test b (kernel (remaining i j) (conditional A i j)) := by
  have h := (conditioning p i j ne).2.2.2
  have he : (fun w => bell (block I A)⁻¹ (splitPair (pivot i j ne) (0,w))) =
      kernel (remaining i j) (conditional A i j) := by
    funext w
    rw [bell,restrict_quad (pivot i j ne) h]
    rfl
  exact (face (pivot i j ne) (block_posDef p).inv b).trans (by rw [he])

end PachSelection.Orthant.Flux
