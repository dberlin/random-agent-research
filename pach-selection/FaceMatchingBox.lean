module

public import FaceMatchingSchur

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Matching
open Real Disphenoid

structure Box (s a A b B c C : ℝ) : Prop where
  lower : 0 < s
  upper : s ≤ 0.04
  sum : 6*s ≤ a+A+b+B+c+C
  ea : a ≤ 6.16*s
  eA : A ≤ 6.16*s
  eb : b ≤ 6.16*s
  eB : B ≤ 6.16*s
  ec : c ≤ 6.16*s
  eC : C ≤ 6.16*s
  da : |a-A| ≤ 0.510
  db : |b-B| ≤ 0.510
  dc : |c-C| ≤ 0.510

variable {s a A b B c C : ℝ}

lemma Box.swap (h : Box s a A b B c C) : Box s A a b B C c :=
  ⟨h.lower,h.upper,by linarith only [h.sum],h.eA,h.ea,h.eb,h.eB,h.eC,h.ec,
    (abs_sub_comm A a).trans_le h.da,h.db,(abs_sub_comm C c).trans_le h.dc⟩

lemma Box.rotate (h : Box s a A b B c C) : Box s b B c C a A :=
  ⟨h.lower,h.upper,by linarith only [h.sum],h.eb,h.eB,h.ec,h.eC,h.ea,h.eA,h.db,h.dc,h.da⟩

lemma Box.limits (h : Box s a A b B c C) : -0.6278 ≤ a ∧ a ≤ 0.2464 := by
  have hh := (abs_le.mp h.da).1
  constructor <;> linarith only [hh,h.ea,h.eb,h.eB,h.ec,h.eC,h.sum,h.upper]

lemma Box.pair (h : Box s a A b B c C) : 0 < 1-a^2 := by
  nlinarith only [h.limits.1,h.limits.2]

lemma Box.product (h : Box s a A b B c C) : b*B+c*C ≤ 5*0.2464^2 := by
  let p := (b+B)/2
  let q := (c+C)/2
  have hp : p ≤ 0.2464 := by unfold p; linarith only [h.eb,h.eB,h.upper]
  have hq : q ≤ 0.2464 := by unfold q; linarith only [h.ec,h.eC,h.upper]
  have hsum : -0.2464 ≤ p+q := by unfold p q; linarith only [h.sum,h.ea,h.eA,h.upper]
  have h₁ : b*B ≤ p^2 := by unfold p; linarith only [sq_nonneg (b-B)]
  have h₂ : c*C ≤ q^2 := by unfold q; linarith only [sq_nonneg (c-C)]
  have hs : (p+q)^2 ≤ 0.2464^2+0.2464*(p+q)+0.2464^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr hsum) (show 0 ≤ 2*0.2464-(p+q) by linarith)]
  linarith only [h₁,h₂,hs,hsum,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hq)]

lemma Box.numerator_pos (h : Box s a A b B c C) (ha : 0 < a+A) (hd : 0 < a-A)
    (hr : |b-B| ≤ a-A) (hu : |c-C| ≤ a-A) :
    numerator a A b B c C < numerator A a b B C c := by
  have he : (b-B)*(c-C)/(a-A) ≤ a-A := by
    apply (div_le_iff₀ hd).mpr
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul hr hu (abs_nonneg _) hd.le
  have haa := h.limits.2
  have hp : -0.2464^2 ≤ a*A := by
    linarith only [mul_nonneg (show 0 ≤ a by linarith) ha.le,
      mul_nonneg (sub_nonneg.mpr haa) (show 0 ≤ 0.2464+a by linarith)]
  apply sub_pos.mp
  rw [numerator_gap hd]
  exact mul_pos hd (by linarith only [hp,h.product,he,ha,haa])

/-- Isolate the scalar sufficient inequality on the nonpositive-mean box.
All positive-mean comparisons are handled without an interval certificate. -/
def NegativeTest : Prop := ∀ s a A b B c C : ℝ, Box s a A b B c C → a+A ≤ 0 →
    0 < a-A → |b-B| ≤ a-A → |c-C| ≤ a-A →
    let D := √(delta a A b B c C)
    let L := numerator a A b B c C
    let M := numerator A a b B C c
    let R := 1+a*A-(b*B+c*C)-(b-B)*(c-C)/(a-A)
    let h := -(a+A)/2
    let u := √(1-a^2)
    let v := √(1-A^2)
    let x := L/(D*u)
    let y := M/(D*v)
    h*u*theta y*D*(1+(x^2+x*y+y^2)/3) < R*v*(u+v)/2+h*M

lemma box_rate (ht : NegativeTest) (h : Box s a A b B c C) (hd : 0 < a-A)
    (hr : |b-B| ≤ a-A) (hu : |c-C| ≤ a-A) (he : 0 < delta a A b B c C) :
    theta (numerator A a b B C c/(√(delta a A b B c C)*√(1-A^2)))/√(1-A^2) <
    theta (numerator a A b B c C/(√(delta a A b B c C)*√(1-a^2)))/√(1-a^2) := by
  have h₁ := Real.sqrt_pos.mpr h.pair
  have h₂ := Real.sqrt_pos.mpr h.swap.pair
  have h₃ := Real.sqrt_pos.mpr he
  rcases le_or_gt (a+A) 0 with ha|ha
  · exact nonpositive_mean h₃ h₁ h₂ hd (show 0 ≤ -(a+A)/2 by linarith)
      (numerator_gap hd) (by linarith only [Real.sq_sqrt h.pair.le,Real.sq_sqrt h.swap.pair.le])
      (ht _ _ _ _ _ _ _ h ha hd hr hu)
  exact positive_mean h₃ h₁ (Real.sqrt_le_sqrt (by linarith only [mul_pos hd ha]))
    (h.numerator_pos ha hd hr hu)

end PachSelection.Orthant.Matching
