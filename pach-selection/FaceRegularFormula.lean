module

public import FaceRegularKernel
public import PachAngleMinimum

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Orthant Orthant.HalfNormal Real Matrix Finset MeasureTheory
variable {n : ℕ}
local notation "ι" => Fin (n+2)

theorem regular_tilt {I : Finset ι} {h : ℝ} (hh : 0 < h) (he : h+I.card = (n:ℝ)+2) :
    regularAngle I = HalfNormal.mass (↥I) h/((√(2*π))^I.card*√(h/(n+2))) := by
  have hc : I.card < n+2 := by
    have h₁ : (I.card:ℝ) < (n:ℝ)+2 := by linarith only [he,hh]
    exact_mod_cast h₁
  let r := √(((n:ℝ)+1)/(n+2))
  let A := fun i j => r*r*regular n i j
  have hr : 0 < r := by unfold r; positivity
  have hs : r*r = ((n:ℝ)+1)/(n+2) := by rw [← sq,Real.sq_sqrt (by positivity)]
  have hm (i : ι) (_ : i ∈ I) : 0 < r := hr
  have hp := block_posDef (scaled_positive (regular_positive hc) hm)
  have hb : block I A = regularBlock (↥I) ((n:ℝ)+2) := by
    ext i j
    simp only [A,block,of_apply,regularBlock,Matrix.sub_apply,Matrix.one_apply,hs,regular,Subtype.val_inj,s]
    split <;> field_simp <;> ring
  have hd : (block I A).det = h/((n:ℝ)+2) := by
    rw [hb,block_det,Fintype.card_coe]
    field_simp
    linarith only [he]
  have hw (x : ↥I → ℝ) : Flux.mask true x*kernel I A x = weighted h x := by
    change Flux.mask true x*Flux.bell (block I A)⁻¹ x = _
    rw [hb,block_inverse hh (by positivity) (by rw [Fintype.card_coe]; exact he),precision_weight]
  rw [regularAngle,← scaled_probability (regular_positive hc) hm]
  change probability I A = _
  rw [Flux.probability_eq,Flux.mass hp,hd,Flux.test]
  simp only [hw,HalfNormal.mass]

end PachSelection.FacetWeights

namespace PachSelection.FacetSimplex
open Orthant Orthant.HalfNormal Real Matrix Finset FacetWeights
variable {n q : ℕ}

theorem benchmark_formula (hqn : q ≤ n) {h : ℝ} (hh : 0 < h) (he : h+q = (n:ℝ)+2) :
    benchmark hqn = HalfNormal.mass (Fin q) h/((√(2*π))^q*√(h/(n+2))) := by
  obtain ⟨I,hi⟩ := faces_nonempty hqn
  have hc := mem_faces.mp hi
  let e : ↥I ≃ Fin q := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin,hc])
  rw [benchmark_eq hqn hc,regular_tilt hh (by rw [hc]; exact he),mass_congr h e,hc]

lemma benchmark_positive (hqn : q ≤ n) : 0 < benchmark hqn := by
  obtain ⟨I,hi⟩ := faces_nonempty hqn
  have hc := mem_faces.mp hi
  have hp := regular_positive (show I.card < n+2 by omega)
  rw [benchmark_eq hqn hc,regularAngle,probability_sqrt hp]
  exact mask_pos (sqrt_block hp).1

end PachSelection.FacetSimplex
