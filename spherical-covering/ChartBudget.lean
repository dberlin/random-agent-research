module

public import ChartExitGrid
public import ChartQuotient

@[expose] public section
noncomputable section
namespace SphericalCovering.ChartBudget
open ChartConcentration ChartQuotient ChartQuotient.Input ChartGaussian.TestData Real Set

/-! A cell-wide error budget for a moving affine reference. The lower
bounds on the two curvatures are independent: the common charts take
zero credit for price curvature, but keep the transverse slope. -/

variable {n N : ℕ} {I : Hull} {d : Input n} {r z t : ℝ}

def shrink (Δ Q u : ℝ) := min u (Δ/(4*Q*(1-u)))

lemma shrink_le {Δ Q q u v : ℝ} (hΔ : 0 ≤ Δ) (hq : 0 < q) (hQ : q ≤ Q)
    (hu : u ≤ v) (hv : v < 1) : shrink Δ Q u ≤ shrink Δ q v := by
  have hp := sub_pos.mpr hv
  apply min_le_min hu
  exact div_le_div_of_nonneg_left hΔ (by positivity)
    (mul_le_mul (mul_le_mul_of_nonneg_left hQ (by norm_num)) (sub_le_sub_left hu _)
      hp.le (by have := hq.trans_le hQ; positivity))

structure Budget where
  Δ : ℝ
  b : ℝ
  B : ℝ
  e : ℝ
  η : ℝ

namespace Budget
variable (p : Budget)

def q (I : Hull) := I.mult.lo*I.h.lo^2*p.b

def w (I : Hull) := shrink p.Δ (p.q I) (shrink p.Δ (p.q I) p.η)

def mass (I : Hull) := p.Δ/(1-p.w I)

/-- All comparisons use endpoints of the quotient enclosures. -/
structure Pass (n : ℕ) (I : Hull) : Prop where
  dimension : 3 < n
  high : I.delta.hi ≤ p.Δ
  delta : 0 ≤ p.Δ
  mean : 0 < I.h.lo
  upper : 0 < I.H.lo
  mult : 0 < I.mult.lo
  excess : 0 < I.gap.lo
  slope : 0 < p.b
  ceiling : 0 ≤ p.B
  lower : p.b*(I.H.hi*I.gap.hi) ≤ I.k₂.lo
  higher : I.k₂.hi ≤ p.B*(I.H.lo*I.gap.lo)
  curvature : I.mult.hi*((n+1:ℝ)/(n:ℝ)^2) ≤ 2*I.h.lo*(1/I.gap.hi)
  small : √(p.Δ/(I.mult.lo*p.b))/I.h.lo ≤ p.η
  less : p.η < 1
  cost : p.mass I/p.q I+p.η ≤ 1
  positive : 0 ≤ p.e
  error : p.B*p.Δ/I.mult.lo ≤ p.e^2

variable {p} (a : p.Pass n I)
include a

lemma Pass.w_lt : p.w I < 1 :=
  lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) a.less

lemma Pass.slope_mem {K : ℝ} (x : I.Contains n t K) : exitSlope n t ∈ Icc p.b p.B := by
  have hu := a.upper.trans_le x.H.1
  have hg := a.excess.trans_le x.gap.1
  rw [exitSlope,mem_Icc,le_div_iff₀ (mul_pos hu hg),div_le_iff₀ (mul_pos hu hg)]
  constructor
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul x.H.2 x.gap.2 hg.le (hu.le.trans x.H.2))
      a.slope.le).trans (a.lower.trans x.k₂.1)
  · exact x.k₂.2.trans (a.higher.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul x.H.1 x.gap.1 a.excess.le hu.le) a.ceiling))

lemma Pass.bounds {K : ℝ} (x : I.Contains n t K) (s : Reference n)
    (hh : s.h = exitH (n-1) t) (hC : s.C = multiplier n t) (hb : s.b = exitSlope n t)
    (hk : s.k = 0) :
    s.eta p.Δ < 1 ∧ (s.fSq p.Δ/s.Q+s.eta p.Δ ≤ 1 ∧ s.b*p.Δ/s.C ≤ p.e^2) ∧
      s.fSq p.Δ ≤ p.mass I := by
  have h₁ := a.mean
  have h₂ := a.mult
  have h₃ := a.slope
  have hm : I.h.lo ≤ s.h := hh ▸ x.h.1
  have hc : I.mult.lo ≤ s.C := hC ▸ x.mult.1
  have hs : s.b ∈ Icc p.b p.B := hb ▸ a.slope_mem x
  have hd := a.delta
  have hq : 0 < p.q I := mul_pos (mul_pos h₂ (pow_pos h₁ 2)) h₃
  have hQ : p.q I ≤ s.Q := mul_le_mul (mul_le_mul hc (pow_le_pow_left₀ h₁.le hm 2)
    (sq_nonneg _) s.Cpos.le) hs.1 h₃.le (by have := s.Cpos; positivity)
  have hη : s.eta p.Δ ≤ p.η := by
    rw [Reference.eta,hk,zero_add]
    exact (div_le_div₀ (sqrt_nonneg _) (sqrt_le_sqrt (div_le_div_of_nonneg_left hd (mul_pos h₂ h₃)
      (mul_le_mul hc hs.1 h₃.le s.Cpos.le))) h₁ hm).trans a.small
  have hw := shrink_le hd hq hQ hη a.less
  have hw' := shrink_le hd hq hQ hw (lt_of_le_of_lt (min_le_left _ _) a.less)
  have hf : s.fSq p.Δ ≤ p.mass I :=
    div_le_div_of_nonneg_left hd (sub_pos.mpr a.w_lt) (sub_le_sub_left hw' _)
  have hf' : 0 ≤ p.mass I := div_nonneg hd (sub_nonneg.mpr a.w_lt.le)
  exact ⟨hη.trans_lt a.less,⟨(add_le_add (div_le_div₀ hf' hf hq hQ) hη).trans a.cost,
    (div_le_div₀ (mul_nonneg a.ceiling hd) (mul_le_mul_of_nonneg_right hs.2 hd) h₂ hc).trans a.error⟩,hf⟩

/-- The same finite checks give a valid initial reference and total
squared error bound at every point of the closed affine cell. -/
theorem Pass.initial (check : d.Check N I) (hz : |z| ≤ 1)
    (hK : capParameter n r = d.k+d.w*z) :
    ∃ h : Initial n r, h.t = d.c+d.v*z ∧ h.Δ = p.Δ ∧ h.e = p.e ∧ h.ref.fSq h.Δ ≤ p.mass I := by
  let t := d.c+d.v*z
  have x : I.Contains n t (capParameter n r) := hK.symm ▸ check.sound hz
  have ht : t ∈ Ico (0:ℝ) 1 := check.cap.inner hz
  have ht' : t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [ht.1],ht.2⟩
  have hg := a.excess.trans_le x.gap.1
  have test : multiplier n t*((n+1:ℝ)/(n:ℝ)^2) ≤
      2*exitH (n-1) t*(1/(exitH (n-1) t-t)+2*0*exitH (n-1) t) := by
    rw [mul_zero,zero_mul,add_zero]
    exact (mul_le_mul_of_nonneg_right x.mult.2 (by positivity)).trans (a.curvature.trans
      (mul_le_mul (mul_le_mul_of_nonneg_left x.h.1 (by norm_num))
        (div_le_div_of_nonneg_left zero_le_one hg x.gap.2)
        (one_div_pos.mpr (hg.trans_le x.gap.2)).le (mul_nonneg (by norm_num) (a.mean.le.trans x.h.1))))
  let s := referenceAt (by have := a.dimension; omega : 3 ≤ n) ht le_rfl test
  obtain ⟨hη,hcost,hf⟩ := a.bounds x s rfl rfl rfl rfl
  have hΔ : s.budget (capParameter n r) ≤ p.Δ := x.delta.2.trans a.high
  exact ⟨⟨a.dimension,t,0,ht,le_rfl,test,fun _ hc _ => ChartExitGrid.curve_zero a.dimension ht' hc,
    p.Δ,p.e,a.positive,hΔ,hη,Or.inl hcost⟩,rfl,rfl,rfl,hf⟩

end Budget
end SphericalCovering.ChartBudget
