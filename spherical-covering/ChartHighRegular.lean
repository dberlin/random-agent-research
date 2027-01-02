module

public import ChartHighRegularPositive
public import ChartHighRegularSingle
public import ChartHighRowsData
public import ChartMiddleCoupledRows

@[expose] public section
namespace SphericalCovering.ChartHighRegular
open ChartGaussian.Moments ChartGaussian.Moments.Mass.Taylor
open ChartMiddle ChartMiddle.Cost ChartMiddle.Coupled ChartHighQuotient ChartQuotient

set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

private lemma moments_ok : Checked 101 table offBall := by
  apply Compute.checked table_fits off_fits
  apply List.all_eq_true.mpr
  intro t ht
  dsimp only
  apply List.all_eq_true.mpr
  intro p hp
  split
  · rename_i he
    apply List.all_eq_true.mpr
    intro j _
    have h : (List.range 6).all (dimensionPass j) = true := by
      cases j; exact checkedPositive; exact checkedSingle
    have hh := List.all_eq_true.mp h _ ht
    have hh' := List.all_eq_true.mp hh _ hp
    rw [ite_eq_left he] at hh'
    exact hh'
  · rfl

/- Compare the signed polynomial before taking the quotient. An interval
product of independent numerator and denominator ranges would discard the
cancellation between the large Gaussian factors. -/
def test (a b : Model) (I : Box) :=
  ChartHighQuotient.check a b (rat ((I.lo+I.hi)/2)) (rat I.lo) (rat I.hi)

def pass (j : Bool) :=
  let d := bank 101 j []
  test (Compute.E bank 101 j) d (ChartHighRows.E j) &&
  test (Compute.L bank 101 j) d (ChartHighRows.L j) &&
  (Regular.patterns 6).all fun p =>
    if p.sum = 6 ∧ p.SortedGE then test (bank 101 j p) d (ChartHighRows.cubes j p) else true

private lemma verified : pass false = true ∧ pass true = true := by decide +kernel

private lemma test_sound {a b : Model} {A B : Ball} {I : Box}
    (ha : a.Fits A) (hb : b.Fits B) (ht : test a b I = true) :
    (Ratio.mk A B).Checks I.real (-1) 1 :=
  checks ha hb (rat_at ((I.lo+I.hi)/2)) (rat_at I.lo) (rat_at I.hi) ht

private lemma positivity (j : Bool) :
    0 < (table 101 j []).lower ((-1+1)/2) ((1- -1)/2) := by
  have h : pass j = true := by cases j; exact verified.1; exact verified.2
  simp only [pass,Bool.and_eq_true] at h
  have hh := h.1.1
  simp only [test,ChartHighQuotient.check,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hp : 0 < (bank 101 j []).lower.span.lo :=
    div_pos (sub_pos.mpr (by exact_mod_cast hh.1.1)) JetBall.pos
  exact hp.trans_le (JetBall.has_iff.mp (table_fits 101 j []).lower).1

private lemma enclosed {z a u c : ℝ} {F : Base} (hz : |z| ≤ 1)
    (h : Coupled.Context table offBall F 101 a u z c) : ChartHighRows.Enclosed u F := by
  have hv (j) : pass j = true := by cases j; exact verified.1; exact verified.2
  constructor
  · intro j w
    have hh := hv j
    simp only [pass,Bool.and_eq_true] at hh
    obtain ⟨he,hl⟩ := h.orbit j w
    exact ⟨(test_sound (Compute.E_fits table_fits 101 j) (table_fits ..) hh.1.1).mem hz he,
      (test_sound (Compute.L_fits table_fits 101 j) (table_fits ..) hh.1.2).mem hz hl⟩
  intro j v p hp hs ht
  have hh := hv j
  simp only [pass,Bool.and_eq_true] at hh
  have hc := List.all_eq_true.mp hh.2 p (Regular.patterns_mem hs.positive ht.le)
  rw [ite_eq_left ⟨ht,hp⟩] at hc
  exact (test_sound (table_fits 101 j p) (table_fits ..) hc).mem hz (h.raw j hs hp (Or.inr ht))

private lemma coord_eq (z : ℝ) :
    coord regularPanel width z = 43/250 + 13/5000*z := by
  have hr : 0 < (Grid.radius 365 (43/250):ℝ) :=
    Rat.cast_pos.mpr (Grid.radius_pos ⟨by decide,by decide⟩ (by norm_num))
  simp only [coord,regularPanel,JetBall.panel,width,Rat.cast_div,Rat.cast_ofNat]
  rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']

/-- The single checkpoint covers the entire regular parameter range, using
one set of eight certified ledger entries at each parameter. -/
theorem inputs (chain : Chain 101 regularPanel) : ChartHighRows.Inputs := by
  intro u hu
  let z := (u - 18.2)/0.26
  have hz : |z| ≤ 1 := by
    unfold z
    have hp : (0:ℝ) < 0.26 := by norm_num
    rw [abs_le,le_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith only [hu.1,hu.2]
  have ht : |(width:ℝ)| < 1 := by norm_num [width,Grid.radius]
  have hv : 0 < (2:ℝ)^290*(1+19/200*z)^8 := by
    have h : 0 < 1+19/200*z := by linarith [(abs_le.mp hz).1]
    positivity
  refine ledger (n := 101) (b := fun m j => table m j []) chain ⟨le_rfl,rfl⟩ hz ht ?_ hv
    (multiplier_at hz) ?_ ?_
  · intro m j
    exact div_nonneg (Nat.cast_nonneg _) JetBall.pos.le
  · intro m hm h₁ h₂ j x hx
    exact base_has hz (m := m) (by simp; omega) j hx
  · intro F hf
    rw [coord_eq] at hf
    have he : u = 1+((101:ℕ)-1:ℝ)*(43/250 + 13/5000*z) := by
      unfold z
      simp only [Nat.cast_ofNat]
      ring
    have h₀ : 0 ≤ 43/250 + 13/5000*z := by linarith [(abs_le.mp hz).1]
    have h₁ : 43/250 + 13/5000*z < 1 := by linarith [(abs_le.mp hz).2]
    exact enclosed (a := 43/250 + 13/5000*z)
      (c := 2^290*(1+19/200*z)^8*Mass.factor 101 (43/250 + 13/5000*z)) hz
      ⟨moments_ok,by decide,hz,Ball.affine_has _ _ _,h₀,h₁,hf,he,positivity⟩

end SphericalCovering.ChartHighRegular
