module

public import ExteriorConeTransfer
public import ExteriorConePrice
public import ExteriorConeAux
public import ExteriorConeCurvature

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real ConeTransfer Slope

variable {s : Strip} {n : ℕ} {K T t x : ℝ}

def left : Strip → ℝ
  | .first | .second => -2
  | .third => -9/4

def rightCut : Strip → ℝ
  | .first => 2
  | .second => 21/8
  | .third => 13/4

def aux (hs : s.Covers n K) (t T x : ℝ) :=
  let p := (profile hs).complete hs
  let d := p.cShift n K (centerPrice s n K) (reference n K t)
  auxNumerator s n K T x (degree s) (C16.C s n K) (C16.B s n K) d 0 ((actual hs t).j T)

def Point (hs : s.Covers n K) (t T x : ℝ) :=
  let P := (actual hs t).cost n K (centerPrice s n K) T x
  let w := 1+s.b.ap*rayExcess n K (centerPrice s n K) t x
  0 ≤ P ∧ (rayV n K T x * (angularN n x / angularM n x))^2 ≤ s.b.av*w*P ∧
    ((actual hs t).aux s n K T x)^2 ≤ s.b.aj*w*P

/-- The middle test involves only moments. The two zeros at the axis are
retained, so the closed boxes may straddle the diagonal. -/
structure Middle (hs : s.Covers n K) (t T x A W B : ℝ) : Prop where
  price : (x-axis n K T)^2*A ≤ Cone.price hs t T x
  weight : W ≤ angularM n x*(1+s.b.ap*rayExcess n K (centerPrice s n K) t x)
  aux : (Cone.aux hs t T x)^2 ≤ (x-axis n K T)^2*B^2
  nonneg : 0 ≤ A
  positive : 0 ≤ W
  first : (√K*angularN n x)^2 ≤ s.b.av*A*W
  second : B^2 ≤ s.b.aj*A*W

theorem Middle.point {A W B : ℝ} {hs : s.Covers n K}
    (h : Middle hs t T x A W B) (hx : x ∈ SignedTangent.band n) : Point hs t T x := by
  have hp : angularM n x * (actual hs t).cost n K (centerPrice s n K) T x = Cone.price hs t T x :=
    price_exact hs t T hx
  have hj : angularM n x * (actual hs t).aux s n K T x = Cone.aux hs t T x :=
    corrected_aux_exact hs hx
  have hf : Factors s (angularM n x) (angularN n x) (√K) (x-axis n K T)
      ((actual hs t).cost n K (centerPrice s n K) T x) ((actual hs t).aux s n K T x)
      (rayExcess n K (centerPrice s n K) t x) A W B :=
    ⟨h.price.trans_eq hp.symm,h.weight,by rw [hj]; exact h.aux,h.nonneg,h.positive,h.first,h.second⟩
  exact hf.transfer (mass_pos_ray (by linarith [hs.1]) hx)

theorem middle_of_divided (hs : s.Covers n K) (hT : T ∈ Set.Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band n) {A W B : ℝ}
    (ha : A ≤ priceFactor hs t T x) (hb : (auxFactor hs t T x)^2 ≤ B^2)
    (hw : W ≤ angularM n x*(1+s.b.ap*rayExcess n K (centerPrice s n K) t x))
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hv : (√K*angularN n x)^2 ≤ s.b.av*A*W)
    (hj : B^2 ≤ s.b.aj*A*W) : Middle hs t T x A W B := by
  obtain ⟨hp,hq⟩ := divided hs hT t x
  refine ⟨?_,hw,?_,hA,hW,hv,hj⟩
  · exact (mul_le_mul_of_nonneg_left ha (sq_nonneg _)).trans_eq
      (hp.trans (price_exact hs t T hx))
  · have e : (x-axis n K T)*auxFactor hs t T x = aux hs t T x :=
      hq.trans (corrected_aux_exact hs hx)
    rw [← e,mul_pow]
    exact mul_le_mul_of_nonneg_left hb (sq_nonneg _)

theorem cones_of_regions (hs : s.Covers n K)
    (neg : ∀ T ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ SignedTangent.band n, x ≤ left s →
      T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) → Point hs t T x)
    (pos : ∀ T ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ SignedTangent.band n, rightCut s ≤ x →
      T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) → Point hs t T x)
    (mid : ∀ T ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Set.Icc (left s) (rightCut s),
      T ≤ 1-(√K-x)^2/(2*n) → (x < √K*T → (√K*T-x)^2/n ≤ (1-K/n)*(1-T^2)) →
      ∃ A W B, Middle hs t T x A W B) : Cones hs t := by
  intro T hT x hx hf hg
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hb : x ∈ SignedTangent.band n := by
    have hr := Real.sq_sqrt hn.le
    have := Real.sqrt_nonneg (n:ℝ)
    constructor <;> nlinarith
  rcases le_or_gt x (left s) with hl|hl
  · exact neg T hT x hb hl hf
  rcases le_or_gt (rightCut s) x with hr|hr
  · exact pos T hT x hb hr hf
  have hk : K ≤ n := hs.2.2.2.trans (le_trans (by cases s <;> norm_num [Strip.b]) hs.1)
  obtain ⟨A,W,B,H⟩ := mid T hT x ⟨hl.le,hr.le⟩ hg
    (reversed hn (by linarith [hs.2.1]) hk hT.1 hx hf)
  exact H.point hb

end SphericalCovering.AngularLoss.Exterior.C16.Cone
