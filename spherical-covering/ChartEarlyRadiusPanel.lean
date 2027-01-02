module

public import ChartEarlyStep

@[expose] public section
namespace SphericalCovering.ChartEarly.RadiusPanel
open Real Set ChartConcentration ChartGaussian ChartGaussian.Direct ChartMesh ChartQuotient.Input

/-! A root lower bound may have slack at its left endpoint. Testing the
quadratic on the half-line, rather than only testing its initial slope,
handles both the trough near zero and all the increasing tail rows. -/

structure Coeff where
  a₁ : ℚ
  a₂ : ℚ
  a₃ : ℚ
  a₄ : ℚ
  a₅ : ℚ
  a₆ : ℚ
  intercept : ℚ
  slope : ℚ

def quad (a b c : ℚ) := decide (0 < a ∧ 0 ≤ c ∧ (0 ≤ b ∨ b^2 ≤ 4*a*c))

variable (a : Coeff)

def Coeff.start (x : ℚ) : ℚ :=
  let q := a.a₄^2+2-1415/1000*a.a₁+a.a₂*x^2-a.a₃*x-x^2/41
  (Nat.sqrt (q.num.toNat*10^14/q.den):ℚ)/10^7-a.a₄

def Coeff.valid (x s b R : ℚ) :=
  decide (0 < s ∧ 0 ≤ b) &&
  quad (a.a₂-1/41-b^2) (2*(a.a₂-1/41)*x-a.a₃-2*(s+a.a₄)*b)
    (2-1415/1000*a.a₁+a.a₂*x^2-a.a₃*x-x^2/41-s^2-2*a.a₄*s) &&
  quad (R*b^2) (2*R*s*b-a.a₅*b-a.a₆) (R*s^2-a.a₅*s-a.a₆*x)

def Coeff.ok (x R : ℚ) := a.valid 0 a.intercept a.slope R || a.valid x (a.start x) (1/10) R

/-- Scalar targets for the panel beginning at K=25/4. -/
def quarter : Coeff := ⟨142/1000,1185/1000,282/1000,565/1000,1025/1000,64/1000,875/1000,60/1000⟩

lemma quarter_base : quarter.ok 0 (59/50) = true := by decide +kernel

noncomputable section
variable {a} {A B C s b x R : ℚ} {ρ r u χ : ℝ}

def Coeff.costs (a : Coeff) : ChartRadiusBox.Box := ⟨a.a₁,-(a.a₂:ℝ),a.a₃,a.a₄,a.a₅,a.a₆⟩

lemma along (h : quad A B C = true) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ (A:ℝ)*y^2+B*y+C := by
  obtain ⟨ha,hc,hb⟩ := of_decide_eq_true h
  have ha' : (0:ℝ) < A := by exact_mod_cast ha
  have hc' : (0:ℝ) ≤ C := by exact_mod_cast hc
  rcases hb with hb|hb
  · have hb' : (0:ℝ) ≤ B := by exact_mod_cast hb
    positivity
  · have hd : (B:ℝ)^2 ≤ 4*A*C := by exact_mod_cast hb
    apply nonneg_of_mul_nonneg_right _ ha'
    linarith only [sq_nonneg (2*(A:ℝ)*y+B),hd]

lemma Coeff.affine (hv : a.valid x s b R = true) (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 39) (hx : (x:ℝ) ≤ ρ) :
    Row a.costs 41 ρ ρ 1.415 ((s:ℝ)+b*(ρ-x)) R := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hs,hb⟩,h₁⟩,h₂⟩ := hv
  have h := sub_nonneg.mpr hx
  have hi := along h₁ h
  have hj := along h₂ h
  push_cast at hi hj
  refine ⟨hr,by norm_num,?_,by positivity,?_,?_⟩
  · norm_num
    nlinarith only [hr',sq_nonneg ρ,mul_nonneg (sq_nonneg ρ) (sub_nonneg.mpr hr')]
  · refine le_trans ?_ (sub_le_sub
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (le_max_left _ _)) (by norm_num : (0:ℝ) ≤ 41)) le_rfl)
    norm_num [costs]
    linarith only [hi]
  · simp only [costs]; linarith only [hj]

lemma Coeff.row (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 39) (hv : a.ok x R = true) (hx : (x:ℝ) ≤ ρ) :
    ∃ σ, Row a.costs 41 ρ ρ 1.415 σ R := by
  simp only [ok,Bool.or_eq_true] at hv
  rcases hv with hb|ht
  · exact ⟨_,affine hb hr hr' (by simpa using hr)⟩
  exact ⟨_,affine ht hr hr' hx⟩

variable {h : Initial 41 r} {I : Hull} {eκ eL eT eJ lo M : ℝ}

theorem radius (c : Components 41 I a.costs h.e eκ eL eT eJ)
    (hi : I.Contains 41 h.t (capParameter 41 r)) (hm : h.ref.fSq h.Δ ≤ M)
    (hl : lo ≤ 2*cos r^2-1) (m : Charges h u lo M eκ eL eT eJ)
    (hr : 0 ≤ ρ) (hr' : ρ^2 ≤ 39) (hv : a.ok x R = true) (hx : (x:ℝ) ≤ ρ) :
    ChartAssembly.Radius h u ρ χ R := by
  obtain ⟨_,hs⟩ := Coeff.row hr hr' hv hx
  exact .initial (ChartEarly.step c hi hm hl m ⟨le_rfl,le_rfl⟩ hs)

/-- The upper bound for both entry directions depends only on the two
panel endpoints, not on its chart displacement or degree cell. -/
theorem cut {K U w ε D P l cap : ℝ} (hk : K ≤ capParameter 41 r)
    (hu : u ∈ Icc (capParameter 41 r) U) (hun : u < 41)
    (hw : 1-(K-1)/40 ≤ w) (hw' : 2*(1-K/41)-(1-(U-1)/40) ≤ w)
    (hc : 0 ≤ χ) (he : 0 < ε) (hf : Rect.Feasible 41 D P ρ)
    (hp : P ≤ 2 * max (Rect.cut 41 χ ε (1-(u-1)/40))
      (Rect.cut 41 χ ε (2*(1-cos r^2)-(1-(u-1)/40))) ^ 2)
    (hl : l ≤ D) (hlt : 1 < l) (hcap : 0 ≤ cap) (hs : w^2 ≤ (l-1)*cap^2) : ε ≤ cap := by
  let V := 1-(u-1)/40
  have hu₁ : 0 ≤ V := by unfold V; linarith only [hun]
  have hu₂ : V ≤ w := by unfold V; linarith only [hu.1,hk,hw]
  have hu₃ : 2*(1-cos r^2)-V ≤ w := by
    unfold V; norm_num [capParameter] at hk; linarith only [hu.2,hk,hw']
  have h₀ : 0 ≤ Exit.ge 41 χ := by unfold Exit.ge; exact le_min zero_le_one (by positivity)
  have hh : P ≤ 2*(w/ε)^2 := by
    simp only [Rect.cut,ite_eq_left he] at hp
    apply hp.trans
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left
      (le_min h₀ (div_nonneg hu₁ he.le))) ?_ 2) (by norm_num)
    exact max_le ((min_le_right _ _).trans (div_le_div_of_nonneg_right hu₂ he.le))
      ((min_le_right _ _).trans (div_le_div_of_nonneg_right hu₃ he.le))
  have hz : l-1 ≤ (w/ε)^2 := by linarith only [hh,hl,hf.2.1]
  rw [div_pow,le_div_iff₀ (by positivity)] at hz
  exact le_of_sq_le_sq (le_of_mul_le_mul_left (hz.trans hs) (sub_pos.mpr hlt)) hcap

end
end SphericalCovering.ChartEarly.RadiusPanel
