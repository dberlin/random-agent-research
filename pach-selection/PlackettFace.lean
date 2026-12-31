module

public import PlackettCoordinates
public import PlackettIntegral

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Flux
open Matrix MeasureTheory Finset
variable {κ τ : Type} [Fintype κ] [Fintype τ] {P : Matrix κ κ ℝ}

lemma face (e : Fin 2 ⊕ τ ≃ κ) (hp : P.PosDef) (b : Bool) :
    test b (mixed P (e (.inl 0)) (e (.inl 1))) =
      boundary b * test b (fun w => bell P (splitPair e (0,w))) := by
  classical
  let i := e (.inl 0)
  let j := e (.inl 1)
  have ne : i ≠ j := by simp [i,j]
  have swap (x : κ → ℝ) : mixed P i j x = mixed P j i x := by
    have sym : P j i = P i j := congrArg (fun M => M i j) (symmetry hp)
    rw [mixed,mixed,sym,mul_comm ((P *ᵥ x) i)]
  let f (x : κ → ℝ) := mask b x * mixed P i j x
  have hi : Integrable f := masked b (mixed_integrable hp i j)
  change (∫ x, f x) = _
  rw [two_integrals e hi,test,← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [inner_int e hi] with w hw
  let z := splitPair e (0,w)
  have he : (fun p : ℝ × ℝ => f (splitPair e (MeasurableEquiv.finTwoArrow.symm p,w))) =
      square b (mask b w) z i j P := by
    funext p
    dsimp only [f,square]
    rw [mask_split,swap,two_lines]
    change (mask b w * gate b p.1) * gate b p.2 * mixed P j i (line (line z i p.1) j p.2) = _
    rw [mul_assoc]
  rw [he] at hw ⊢
  exact square_integral b (mask b w) z i j hp (read_left e _ w 0) (read_left e _ w 1) ne hw

lemma full_zero (e : Fin 2 ⊕ τ ≃ κ) (hp : P.PosDef) :
    test false (mixed P (e (.inl 0)) (e (.inl 1))) = 0 := by
  rw [face e hp]; simp [boundary]

end PachSelection.Orthant.Flux
