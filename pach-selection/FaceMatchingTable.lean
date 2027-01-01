module

public import FaceMatchingNumerator
public import FaceMatchingCeiling

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Real

/-- A cell certificate only needs five rational square-root brackets:
`U,V,d` from below, `W,e` from above. -/
structure Certificate (l H o P U V d W e : ℝ) : Prop where
  Upos : 0 < U
  Vpos : 0 < V
  dpos : 0 < d
  Wpos : 0 ≤ W
  epos : 0 ≤ e
  Usq : U^2 ≤ 1-(H+P)^2
  Vsq : V^2 ≤ 1-xcap l H o P^2
  dsq : d^2 ≤ detMin l H o P
  Wsq : 1-xfloor l H o P^2 ≤ W^2
  esq : (1-xfloor l H o P^2)*(1-(l+o)^2) ≤ e^2
  rpos : 0 ≤ 1+l^2-P^2-2*0.2464^2-(0.3728-l)
  check : let E := eBound l H o P
          let G := gBound l H o P
          let N := max 0 (-leftBound l H o P)
          let T := ((E/V)^2+(G/U)^2+(E/V)*(G/U))/3
          H*W*(1.571+N/(U*d))*max (d+T/d) (e+T/e) <
            (1+l^2-P^2-2*0.2464^2-(0.3728-l))*U*(U+V)/2-H*N

def Covered : Prop := ∀ h k : ℝ, 0 ≤ h → h ≤ 0.3728 → 0 ≤ k → k ≤ 0.255 →
  ∃ l H o P U V d W e, 0 ≤ l ∧ 0 ≤ o ∧ l ≤ h ∧ h ≤ H ∧ o ≤ k ∧ k ≤ P ∧ H ≤ 0.3728 ∧ P ≤ 0.255 ∧
    Certificate l H o P U V d W e

lemma negative_of_cover (hc : Covered) : NegativeTest := by
  intro s a A b B c C w ha hd hr hu
  let h := -(a+A)/2
  let k := a-A
  let p := (b+B)/2
  let q := (c+C)/2
  let r := b-B
  let u := c-C
  have hh : 0 ≤ h := by unfold h; linarith only [ha]
  have hh' : h ≤ 0.3728 := by unfold h; linarith only [w.sum,w.eb,w.eB,w.ec,w.eC,w.upper]
  obtain ⟨l,H,o,P,U,V,d,W,e,hl,ho,hlh,hhH,hok,hkP,hH,hP,t⟩ := hc h (k/2) hh hh'
    (by unfold k; linarith only [hd]) (by unfold k; linarith only [(abs_le.mp w.da).2])
  have f : Slice l H o P h k p q r u := w.slice ha hd hr hu hl ho hlh hhH hok hkP hH hP
  have h₁ : -h+k/2 = a := by unfold h k; ring
  have h₂ : -h-k/2 = A := by unfold h k; ring
  have h₃ : p+r/2 = b := by unfold p r; ring
  have h₄ : p-r/2 = B := by unfold p r; ring
  have h₅ : q+u/2 = c := by unfold q u; ring
  have h₆ : q-u/2 = C := by unfold q u; ring
  have hR := f.R_bound
  have hL := f.L_abs
  have hM := f.M_abs
  have hN := f.M_low
  have hD := f.det_lower
  have hs := f.radii_sq
  simp only [L,M,h₁,h₂,h₃,h₄,h₅,h₆] at hR hL hM hN hD hs
  have hU : U ≤ √(1-A^2) := Real.le_sqrt_of_sq_le (t.Usq.trans (sub_le_sub_left hs.2.2.2 1))
  have hV : V ≤ √(1-a^2) := Real.le_sqrt_of_sq_le (t.Vsq.trans (sub_le_sub_left hs.2.1 1))
  have hd' : d ≤ √(delta a A b B c C) := Real.le_sqrt_of_sq_le (t.dsq.trans hD)
  have hW : √(1-a^2) ≤ W := (Real.sqrt_le_iff).mpr ⟨t.Wpos,(sub_le_sub_left hs.1 1).trans t.Wsq⟩
  have he : √(delta a A b B c C) ≤ e := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨t.epos,w.delta_ceiling.trans (le_trans ?_ t.esq)⟩
    exact mul_le_mul (sub_le_sub_left hs.1 1) (sub_le_sub_left hs.2.2.1 1) w.swap.pair.le
      (w.pair.le.trans (sub_le_sub_left hs.1 1))
  exact negative_enclosure hh hhH t.rpos hR t.dpos hd' he t.Upos hU t.Vpos hV hW hL hM
    (le_max_left _ _) ((neg_le_neg hN).trans (le_max_right _ _)) t.check

end PachSelection.Orthant.Matching
