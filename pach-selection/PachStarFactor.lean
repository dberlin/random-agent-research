module

public import PachStarDerivative
public import PachFourEdges

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι} {i j k l : ι}

omit [DecidableEq ι] in
lemma star_conditional {u b c d : ℝ} (hd : ∀ p, A p p = 1)
    (hij : A i j = -(u*b)) (hki : A k i = 0) (hkj : A k j = -(u*c))
    (hli : A l i = 0) (hlj : A l j = -(u*d)) (hkl : A k l = 0)
    (hp : 0 < pairDet A i j) : opposite A i j k l = starOpposite u b c d := by
  let D := 1-(u*b)^2
  have he : pairDet A i j = D := by simp [pairDet,hd,hij,D]
  have hD : 0 < D := he ▸ hp
  have hv (p : ι) (r : ℝ) (hi : A p i = 0) (hj : A p j = -(u*r)) :
      conditional A i j p p = (1-u^2*(b^2+r^2))/D := by
    rw [conditional,correction,he,hd,hd,hd,hi,hj]
    field_simp
    unfold D
    ring
  have hc : conditional A i j k l = -(u^2*c*d) / D := by
    rw [conditional,correction,he,hd,hd,hki,hkj,hli,hlj,hkl]
    ring
  rw [opposite,hc,hv k c hki hkj,hv l d hli hlj,div_mul_div_comm,
    sqrt_div' _ (mul_self_nonneg _), ← sq, sqrt_sq hD.le,
    div_div_div_cancel_right₀ hD.ne', ← neg_div, neg_neg]
  rfl

/-- Plackett contribution of one active arm in the star homotopy. -/
lemma star_factor_lower (hP : Plackett ι) (hp : Positive I A)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I) (hcard : I.card = 4)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l)
    {b c d m u : ℝ} (hm : m ≤ 0.275) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (hs : b+c+d = 0) (ht : u ∈ Set.Icc (0:ℝ) 1) (hdg : ∀ p, A p p = 1)
    (h₁ : A i j = -(u*b)) (h₂ : A k i = 0) (h₃ : A k j = -(u*c))
    (h₄ : A l i = 0) (h₅ : A l j = -(u*d)) (h₆ : A k l = 0) :
    b / √(1-(u*b)^2) - 2/π * (u^2 * starCharge (b*c*d)) ≤ b * factor I A i j := by
  rw [four_pair_factor hP hp hi hj hk hl hcard hij hik hil hjk hjl hkl,
    star_conditional hdg h₁ h₂ h₃ h₄ h₅ h₆ (positive_pair_det hp hi hj hij),
    pairDet, hdg, hdg, h₁, neg_sq, one_mul]
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left (star_derivative_bound hm hb hc hd hs ht)
    (show (0:ℝ) ≤ 2/π by positivity)) _).trans_eq ?_
  ring

end PachSelection.Orthant
