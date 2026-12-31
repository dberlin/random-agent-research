module

public import PachTriangleMix
public import PachFourFactor

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
variable {ι : Type} {A : ArrayOn ι} {i j k l : ι}

lemma opposite_formula (hd : ∀ p, A p p = 1) {r x y b c d : ℝ}
    (hij : A i j = -r) (hki : A k i = -x) (hkj : A k j = -y)
    (hli : A l i = -b) (hlj : A l j = -c) (hkl : A k l = -d) :
    opposite A i j k l =
      (d+((x+r*y)*b+(y+r*x)*c)/(1-r^2)) /
        Real.sqrt ((1-explained r x y)*(1-explained r b c)) := by
  have he : pairDet A i j = 1-r^2 := by rw [pairDet,hd,hd,hij,neg_sq,one_mul]
  have hv (p : ι) (u v : ℝ) (hi : A p i = -u) (hj : A p j = -v) :
      conditional A i j p p = 1-explained r u v := by
    rw [conditional,correction,he,hd,hd,hd,hi,hj,hij,explained]
    ring
  rw [opposite,hv k x y hki hkj,hv l b c hli hlj,conditional,correction,he,hd,hd,
    hki,hkj,hli,hlj,hkl,hij]
  ring

lemma triangle_opposites {m r w b c d : ℝ} (hm : 0 < m) (hm' : m ≤ 0.275)
    (hr : r ≤ m) (hw : 0 ≤ w) (hwr : w ≤ r) (hb : b ≤ m) (hc : c ≤ m) (hd : d ≤ m)
    (hs : b+c+d = 0) (hsym : ∀ p q, A p q = A q p) (hdg : ∀ p, A p p = 1)
    (hij : A i j = -r) (hik : A i k = -w) (hjk : A j k = w)
    (hil : A i l = -b) (hjl : A j l = -c) (hkl : A k l = -d) :
    let g := w/(1+r)
    let E := edgeE r w
    let F := edgeF r w
    let z := m/D₀ m
    opposite A i j k l ≤ massAt m b*((1-3*g)*z) + massAt m c*((1+3*g)*z) ∧
    opposite A i k j l ≤ massAt m b*((1-(2*E+F))*z) + massAt m d*((1+E+2*F)*z) ∧
    -opposite A j k i l ≤ massAt m b*(2*m/0.83) := by
  have hr₀ := hw.trans hwr
  have hr' := hr.trans hm'
  have hw' := hwr.trans hr'
  have ht : 0 ≤ r/(1+r) := by positivity
  obtain ⟨ht',he,he',hf,hf'⟩ := edge_coefficients hw hwr hr'
  obtain ⟨hv₁,hv₂,hv₃⟩ := explained_triangle hm' hr hw hwr
  have h₁ := (hsym k i).trans hik
  have h₂ : A k j = -(-w) := (hsym k j).trans (hjk.trans (neg_neg w).symm)
  have h₃ := (hsym l i).trans hil
  have h₄ := (hsym l j).trans hjl
  have h₅ := (hsym l k).trans hkl
  have hjk' : A j k = -(-w) := hjk.trans (neg_neg w).symm
  refine ⟨?_,?_,?_⟩
  · rw [opposite_formula hdg hij h₁ h₂ h₃ h₄ hkl]
    have hden : 1-r^2 ≠ 0 := by nlinarith
    rw [show ((w+r*(-w))*b+(-w+r*w)*c)/(1-r^2) = w/(1+r)*(b-c) by field_simp; ring]
    exact numerator_first hm hm' hb hc hd hs (by positivity)
      ((div_le_div_of_nonneg_right hwr (by positivity)).trans ht')
      (positive_scale hm.le hm' hv₁ (explained_positive hb hc hd hs hr₀ hr'))
  · rw [opposite_formula hdg hik ((hsym j i).trans hij) hjk' h₃ h₅ hjl]
    rw [show c+((r+w*(-w))*b+(-w+w*r)*d)/(1-w^2) = c+edgeE r w*b-edgeF r w*d by
      unfold edgeE edgeF; ring]
    exact numerator_second hm hm' hb hc hd hs (ht.trans he) he' hf hf'
      (positive_scale hm.le hm' hv₂ (explained_positive hb hd hc (by linarith) hw hw'))
  · rw [opposite_formula hdg hjk' hij hik h₄ h₅ hil]
    rw [show b+((r+(-w)*w)*c+(w+(-w)*r)*d)/(1-(-w)^2) = b+edgeE r w*c+edgeF r w*d by
      unfold edgeE edgeF; ring]
    obtain ⟨ha,hβ,hγ,heq⟩ := mass_constraints hm hb hc hd hs
    have ha' : massAt m b ≤ 1 := by linarith
    exact numerator_third hm hb hc hd hs (ht.trans he) he' hf hf'
      (negative_scale hm.le hm' hv₃ (explained_negative hc hd hb (by linarith) hm' hw
        (hwr.trans hr) ha ha' (arm_eq hm b)) ha ha')

end PachSelection.Orthant
