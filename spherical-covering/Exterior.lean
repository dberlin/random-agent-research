module

public import AngularCone
public import AngularCenter

@[expose] public section

/-! Aquila's three strips, §A comparison using the mean coefficient.
All quantities refer to the parameter K of the caps, not the barycentric
parameter of a chart. The normalized density and the signed Gram condition
allow arbitrary independent unit generators. -/

noncomputable section
namespace SphericalCovering.AngularLoss.Exterior
open Module MeasureTheory Finset Real
open scoped Classical

inductive Strip where | first | second | third

structure Bounds where
  lo : ℝ
  hi : ℝ
  kd : ℝ
  root : ℝ
  beta : ℝ
  slope : ℝ
  curvature : ℝ
  delta : ℝ
  maxX : ℝ
  pass : ℝ
  cap : ℝ
  center : ℝ
  floor : ℝ
  av : ℝ
  aj : ℝ
  ap : ℝ
  theta : ℝ
  q₀ : ℝ
  row : ℝ
  cL : ℝ
  cj : ℝ
  cq : ℝ
  jRoot : ℝ
  qRoot : ℝ

def Strip.b : Strip → Bounds
  | .first => ⟨1, (1415/1000)^2, 0.96, 0.79, 0.65, 0.62, 0.25, 0.030, 0.35, 0.05, 0.05, 0.25,
      0.50, 12, 0.14, 8, 0.33, 0.15, 3, 0.001, 0.0002, 201.6, 0.443, 14.20⟩
  | .second => ⟨(141/100)^2, 4, 1.76, 0.83, 0.61, 0.45, 0.75, 0.099, 0.365, 0.156, 0.105, 0.36,
      0.50, 25, 0.13, 8, 0.22, 0.15, 3, 0.001, 0.0002, 230, 0.4891, 15.17⟩
  | .third => ⟨4, 2401/400, 3.64, 0.87, 0.55, 0.26, 1.4, 0.159, 0.34, 0.241, 0.167, 0.36,
      0.48, 50, 0.13, 6, 0.22, 0.20, 2, 0.00031, 0.0001, 500.5, 0.5102, 22.38⟩

def Strip.Covers (s : Strip) (n K : ℝ) := 41 ≤ n ∧ 1 < K ∧ s.b.lo ≤ K ∧ K ≤ s.b.hi

theorem cover {n K : ℝ} (hn : 41 ≤ n) (hk : 1 < K) (ht : 400*K ≤ 2401) :
    ∃ s : Strip, s.Covers n K := by
  by_cases h : K ≤ (1415/1000)^2
  · exact ⟨.first,hn,hk,hk.le,h⟩
  by_cases h' : K ≤ 4
  · exact ⟨.second,hn,hk,by norm_num [Strip.b]; linarith,h'⟩
  exact ⟨.third,hn,hk,le_of_not_ge h',by norm_num [Strip.b]; linarith⟩

variable {n : ℕ} {K d a ℓ β u σ c t : ℝ} {s : Strip}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Basis (Fin n) ℝ E} {r : ℝ} {D : Operator (Fin n)}

local notation "d₀" => regularD n K
local notation "a₀" => regularA n K
local notation "D₀" => chamberDeformation B d₀ a₀

lemma Strip.Covers.bounds (hs : s.Covers n K) :
    41 ≤ (n : ℝ) ∧ 1 < K ∧ K < n ∧ 0 < d₀ ∧ d₀ ≤ 1 ∧ 0 ≤ a₀ ∧
      d₀ + a₀ = 1 ∧ d₀ + n*a₀ = K ∧ s.b.kd ≤ K*d₀ := by
  rcases hs with ⟨hn,hk,hl,hu⟩
  have hn' : 0 < (n:ℝ)-1 := by linarith
  have hkn : K < n := by cases s <;> norm_num [Strip.b] at hu <;> linarith
  have hA : 0 ≤ a₀ := div_nonneg (sub_nonneg.mpr hk.le) hn'.le
  have hd : d₀ + a₀ = 1 := by unfold regularD regularA; field_simp; ring
  have he : d₀ + n*a₀ = K := by unfold regularD regularA; field_simp; ring
  have hp : 0 < d₀ := div_pos (sub_pos.mpr hkn) hn'
  refine ⟨hn,hk,hkn,hp,by linarith,hA,hd,he,?_⟩
  have h : s.b.kd ≤ s.b.lo * (41-s.b.lo)/40 ∧ s.b.kd ≤ s.b.lo ∧ K + s.b.lo ≤ 41 := by
    cases s <;> norm_num [Strip.b] at hu ⊢ <;> linarith
  unfold regularD
  rw [← mul_div_assoc,le_div_iff₀ hn']
  linarith only [h.1,mul_nonneg (sub_nonneg.mpr h.2.1) (sub_nonneg.mpr hn),
    mul_nonneg (sub_nonneg.mpr hl) (show 0 ≤ n-K-s.b.lo by linarith only [h.2.2,hn])]

private lemma bootstrap (s : Strip) {G : (Fin n → ℝ) → (Fin n → ℝ)}
    {b x f p : Fin n → ℝ} (hM : Signed G K) (hn : 41 ≤ (n : ℝ))
    (hK : 0 < K) (hσ : 40/41 ≤ σ) (hℓ : s.b.root ≤ ℓ) (hβ : s.b.beta ≤ β)
    (hQ : s.b.curvature ≤ β*K*u*(K*ℓ)) (h : Tangents G K ℓ β u b x f p)
    (hv : ∀ i, σ^2*b i*G b i ≤ K) (hf : ∑ i, f i ≤ s.b.delta) :
    (∀ i, 0 ≤ p i) ∧ (∀ i, |x i| ≤ s.b.maxX) ∧ (∑ i, p i) ≤ s.b.cap ∧
    (β*K*u*(K*ℓ)) * (∑ i, x i ^ 2) ≤ s.b.delta := by
  have hpos : 0 < s.b.curvature ∧ 0 ≤ s.b.maxX ∧ s.b.maxX < 1 ∧
      s.b.delta < s.b.curvature ∧ s.b.delta ≤ s.b.curvature*s.b.maxX^2 ∧
      s.b.delta ≤ (1-s.b.maxX)*s.b.pass ∧ s.b.pass < 4*s.b.curvature ∧
      4*s.b.curvature*s.b.delta ≤ (4*s.b.curvature-s.b.pass)*s.b.cap := by
    cases s <;> norm_num [Strip.b]
  obtain ⟨hQ₀,hx₀,hx₁,hδ,hxδ,hpass,hpass',hcap⟩ := hpos
  have hl : 0.79 ≤ ℓ := by cases s <;> norm_num [Strip.b] at hℓ ⊢ <;> linarith
  have hb : 0 < β := by cases s <;> norm_num [Strip.b] at hβ <;> linarith
  have hl₀ : 0 < ℓ := by linarith
  have hk := mul_pos hb hK
  let J (i : Fin n) := f i + β*K*(2*b i-ℓ-(1+x i)*b i)
  have hJ : ∑ i, J i ≤ s.b.delta := by
    have he : ∑ i, b i * G b i = K*ℓ * ∑ i, (1+x i)*b i := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by rw [h.coordinate]; ring
    have hm := hM b
    rw [Fintype.card_fin,he] at hm
    have ha : 2 * (∑ i, b i) - n*ℓ - ∑ i, (1+x i)*b i ≤ 0 := by
      apply le_of_mul_le_mul_left _ (mul_pos (mul_pos hK hl₀) (by linarith : 0 < (n:ℝ)))
      linarith only [hm,mul_nonneg hK.le (sq_nonneg ((∑ i, b i)-n*ℓ))]
    simp only [J,sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hk.le ha)).trans hf
  have ht (i) := mul_le_mul_of_nonneg_left (h.lTangent i) hk.le
  have hp (i) : 0 ≤ p i := by linarith only [h.fTangent i,ht i,h.excess i]
  have hbranch (i) : (if 1 < x i then s.b.curvature else s.b.curvature*x i^2) ≤ J i := by
    unfold J
    split_ifs with hx
    · have hsup : 1 < 2*σ^2*ℓ^2 := by
        linarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num) hσ 2)
          (pow_le_pow_left₀ (by norm_num) hl 2) (sq_nonneg _) (sq_nonneg _)]
      have hbi : b i ≤ ℓ := by
        by_contra! hbad
        have hs := hv i
        rw [h.coordinate] at hs
        have h1 := mul_le_mul_of_nonneg_left hsup.le hK.le
        have h2 := mul_le_mul_of_nonneg_left (show 2 ≤ 1 + x i by linarith)
          (show 0 ≤ σ^2*K*ℓ^2 by positivity)
        have h3 := mul_lt_mul_of_pos_left hbad
          (show 0 < σ^2*K*ℓ*(1+x i) by
            have : 0 < σ := by linarith
            have : 0 < 1+x i := by linarith
            positivity)
        linarith only [hs,h1,h2,h3]
      linarith only [h.fTangent i,hQ,mul_nonneg hk.le
        (mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hbi)),
        mul_nonneg (hQ₀.le.trans hQ) (sub_nonneg.mpr hx.le)]
    · linarith only [h.fTangent i,mul_le_mul_of_nonneg_left (ht i)
        (sub_nonneg.mpr (le_of_not_gt hx)),mul_le_mul_of_nonneg_right hQ (sq_nonneg (x i))]
  have hposJ (i) : 0 ≤ J i := by
    apply le_trans _ (hbranch i)
    split <;> positivity
  have hx (i) : |x i| ≤ s.b.maxX := by
    have hi := (hbranch i).trans ((single_le_sum (f := J) (fun j _ => hposJ j) (mem_univ i)).trans hJ)
    split_ifs at hi with hx
    · exact (hδ.not_ge hi).elim
    exact (sq_le_sq.mp (le_of_mul_le_mul_left (hi.trans hxδ) hQ₀)).trans_eq (abs_of_nonneg hx₀)
  have hsmall (i) : (β*K*u*(K*ℓ))*x i^2 ≤ J i ∧
      (1-s.b.maxX)*p i ≤ J i ∧ 4*s.b.curvature*p i - p i^2 ≤ 4*s.b.curvature*J i := by
    have hx' := (le_abs_self _).trans (hx i)
    constructor
    · unfold J
      linarith only [h.fTangent i,mul_le_mul_of_nonneg_left (ht i)
        (sub_nonneg.mpr (hx'.trans hx₁.le))]
    have hq := mul_le_mul_of_nonneg_right hQ (sq_nonneg (x i))
    unfold J
    by_cases hz : 0 ≤ x i
    · have he := mul_le_mul_of_nonneg_left (h.fTangent i) hz
      have hi := congrArg (fun t : ℝ => x i*t) (h.excess i)
      have hu : (1-x i)*p i + s.b.curvature*x i^2 ≤ f i + β*K*(2*b i-ℓ-(1+x i)*b i) := by
        linarith only [he,hi,hq,h.excess i]
      constructor
      · linarith only [hu,mul_nonneg hQ₀.le (sq_nonneg (x i)),mul_le_mul_of_nonneg_right hx' (hp i)]
      linarith only [mul_le_mul_of_nonneg_left hu hQ₀.le,sq_nonneg (p i-2*s.b.curvature*x i)]
    · have hu : p i ≤ f i + β*K*(2*b i-ℓ-(1+x i)*b i) := by
        linarith only [mul_le_mul_of_nonneg_left (ht i) (neg_nonneg.mpr (lt_of_not_ge hz).le),
          hq,h.excess i,mul_nonneg hQ₀.le (sq_nonneg (x i))]
      constructor
      · linarith only [hu,mul_nonneg hx₀ (hp i)]
      linarith only [mul_le_mul_of_nonneg_left hu hQ₀.le,sq_nonneg (p i)]
  have h₁ : (∑ i, p i) ≤ s.b.pass := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hx₁)
    rw [mul_sum]
    exact (sum_le_sum fun i _ => (hsmall i).2.1).trans (hJ.trans hpass)
  have h₂ (i) : (4*s.b.curvature-s.b.pass)*p i ≤ 4*s.b.curvature*J i := by
    have hi := (single_le_sum (f := p) (fun j _ => hp j) (mem_univ i)).trans h₁
    linarith only [(hsmall i).2.2,mul_le_mul_of_nonneg_right hi (hp i)]
  refine ⟨hp,hx,?_,?_⟩
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hpass')
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left hJ (by positivity)) hcap)
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun i _ => h₂ i
  rw [mul_sum]
  exact (sum_le_sum fun i _ => (hsmall i).1).trans hJ

/-- Tests at the regular root. The last inequality is (C5), a bound
involving only the regular ray prices. -/
structure Center (s : Strip) (n : ℕ) (K c t : ℝ) : Prop where
  pos : 0 < c
  band : t ∈ SignedTangent.band n
  equation : SignedTangent.H n t = K * SignedTangent.L n t
  lower : s.b.root ≤ tangentRoot n K t
  upper : tangentRoot n K t ≤ if s = .first then 0.90 else 0.96
  beta : s.b.beta ≤ tangentBeta n K c t
  slope : SignedTangent.slope n t ≤ s.b.slope
  curvature : s.b.curvature ≤
    tangentBeta n K c t * K * SignedTangent.slope n t * (K * tangentRoot n K t)
  regular : ∑ i, (c * rayMean (regularForm n K) i - tangentValue n c t) ≤ s.b.delta

def avg (D : Operator (Fin n)) (K : ℝ) := angularMean D (regularD n K) (regularA n K) K

def p (D : Operator (Fin n)) (K c t : ℝ) :=
  tangentExcess (gram D (regularD n K) (regularA n K)) K (tangentBeta n K c t) (avg D K)
    (fun i => c * rayMean (gramQuadratic D (regularD n K) (regularA n K)) i - tangentValue n c t)

structure Control (s : Strip) (D : Operator (Fin n)) (K c t : ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ p D K c t i
  cap : (∑ i, p D K c t i) ≤ s.b.cap
  low : 0.70 ≤ meanCoordinate (avg D K)
  deficit : n * (tangentRoot n K t - meanCoordinate (avg D K)) * s.b.beta ≤
    s.b.slope * s.b.delta
  center : ∑ i, (avg D K i - tangentRoot n K t)^2 ≤ s.b.center^2

private lemma combine {x y : Fin n → ℝ} {u v P : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hx : ∑ i, x i ^ 2 ≤ u ^ 2 * P) (hy : ∑ i, y i ^ 2 ≤ v ^ 2 * P) :
    ∑ i, (x i + y i)^2 ≤ (u+v)^2*P := by
  have h : u*v*(∑ i, (x i+y i)^2) ≤
      (u+v)*(v*(∑ i, x i^2) + u*(∑ i, y i^2)) := by
    simp only [Finset.mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => by linarith only [sq_nonneg (v*x i-u*y i)]
  apply le_of_mul_le_mul_left _ (mul_pos hu hv)
  exact h.trans ((mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hx hv.le)
    (mul_le_mul_of_nonneg_left hy hu.le)) (add_pos hu hv).le).trans_eq (by ring))

private lemma slope_lower (hs : s.Covers n K) (h : Center s n K c t) :
    0 ≤ SignedTangent.slope n t := by
  have ha : 0 < s.b.beta ∧ 0 < s.b.root ∧ 0 < s.b.curvature := by
    cases s <;> norm_num [Strip.b]
  have hk := zero_lt_one.trans hs.2.1
  exact (pos_of_mul_pos_right (pos_of_mul_pos_left (ha.2.2.trans_le h.curvature)
    (mul_pos hk (ha.2.1.trans_le h.lower)).le) (mul_pos (ha.1.trans_le h.beta) hk).le).le

private lemma center_error (hs : s.Covers n K) (h : Center s n K c t)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} {b x f P : Fin n → ℝ}
    (ht : Tangents G K (tangentRoot n K t) (tangentBeta n K c t) (SignedTangent.slope n t)
      b x f P) (hcap : ∑ i, P i ≤ s.b.cap)
    (hx : tangentBeta n K c t * K * SignedTangent.slope n t * (K * tangentRoot n K t) *
      (∑ i, x i^2) ≤ s.b.delta) :
    ∑ i, (b i-tangentRoot n K t)^2 ≤ s.b.center^2 := by
  let ℓ := tangentRoot n K t
  let β := tangentBeta n K c t
  let u := SignedTangent.slope n t
  let v : ℝ := match s with | .first => 0.17 | .second => 0.27 | .third => 0.27
  have hspec : 0 < v ∧ 0 < s.b.center-v ∧ 0 < s.b.beta ∧
      s.b.slope * (if s = .first then 0.90 else 0.96) * s.b.delta ≤ s.b.beta*v^2 ∧
      s.b.cap ≤ s.b.beta*s.b.lo*(s.b.center-v) ∧ 0 ≤ s.b.delta ∧
      0 ≤ s.b.slope ∧ 0 < s.b.root := by
    cases s <;> norm_num [v,Strip.b]
  obtain ⟨hv,hcv,hb,hv₁,hv₂,hδ,hu₀,hr⟩ := hspec
  have hb₀ : 0 < β := hb.trans_le h.beta
  have hl₀ : 0 < ℓ := hr.trans_le h.lower
  have hu : 0 ≤ u := slope_lower hs h
  have hk : 0 < K := zero_lt_one.trans hs.2.1
  let V (i : Fin n) := -(u * (K*ℓ*x i))
  let W (i : Fin n) := b i - ℓ - V i
  have hV : ∑ i, V i ^ 2 ≤ v^2 * 1 := by
    apply le_of_mul_le_mul_left _ hb₀
    have he := mul_le_mul_of_nonneg_left hx (mul_nonneg hu hl₀.le)
    have he' := mul_le_mul_of_nonneg_right (mul_le_mul h.slope h.upper hl₀.le hu₀) hδ
    simp only [V,neg_sq,mul_pow,← mul_sum]
    unfold u ℓ β at *
    linarith only [he,he',hv₁,mul_le_mul_of_nonneg_right h.beta (sq_nonneg v)]
  have hW (i) : 0 ≤ W i := by
    unfold W V u ℓ
    linarith only [ht.lTangent i]
  have hW' : ∑ i, W i ^ 2 ≤ (s.b.center-v)^2 * 1 := by
    rw [mul_one]
    refine (sum_sq_le_sq_sum_of_nonneg (s := univ) (f := W) (fun i _ => hW i)).trans ?_
    apply pow_le_pow_left₀ (sum_nonneg fun i _ => hW i)
    apply le_of_mul_le_mul_left _ (mul_pos hb₀ hk)
    have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs.2.2.1 hb.le) hcv.le
    have he' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.beta hk.le) hcv.le
    rw [mul_sum]
    refine (sum_le_sum (g := P) fun i _ => ?_).trans
      (hcap.trans (hv₂.trans (he.trans he')))
    unfold W V u ℓ β
    linarith only [ht.fTangent i,ht.excess i]
  have he := combine hv hcv hV hW'
  simpa only [W,add_sub_cancel,add_sub_cancel_right,add_sub_cancel_left,mul_one] using he

private lemma scale_lower (hn : 41 ≤ (n:ℝ)) : 40/41 ≤ radialScale n := by
  have hp : 0 < (n:ℝ) := by linarith
  have h := one_div_le_one_div_of_le (by norm_num) hn
  linarith only [h,(radialScale_bounds hp).1]

private lemma control (hs : s.Covers n K) (h : Center s n K c t)
    (hM : Signed (gram D d₀ a₀) K) {x : Fin n → ℝ}
    (ht : Tangents (gram D d₀ a₀) K (tangentRoot n K t) (tangentBeta n K c t)
      (SignedTangent.slope n t) (avg D K) x
      (fun i => c * rayMean (gramQuadratic D d₀ a₀) i - tangentValue n c t) (p D K c t))
    (hv : ∀ i, radialScale n ^2*avg D K i*gram D d₀ a₀ (avg D K) i ≤ K)
    (hf : ∑ i, (c * rayMean (gramQuadratic D d₀ a₀) i - tangentValue n c t) ≤ s.b.delta) :
    Control s D K c t := by
  obtain ⟨hn,hk,_⟩ := hs.bounds
  obtain ⟨hp,_,hcap,hx⟩ := bootstrap s hM hn (zero_lt_one.trans hk) (scale_lower hn)
    h.lower h.beta h.curvature ht hv hf
  have hu := slope_lower hs h
  have hb : 0 < s.b.beta := by cases s <;> norm_num [Strip.b]
  have hb' := hb.trans_le h.beta
  have hδ : 0 ≤ s.b.delta := by cases s <;> norm_num [Strip.b]
  let u := SignedTangent.slope n t
  let ℓ := tangentRoot n K t
  let β := tangentBeta n K c t
  let z := ∑ i, K*ℓ*x i
  have h₁ : β*(1+K*u)*z ≤ s.b.delta := by
    unfold z
    rw [mul_sum]
    exact (sum_le_sum fun i _ => ht.fTangent i).trans hf
  have h₂ : n * (ℓ-meanCoordinate (avg D K)) ≤ u*z := by
    have ha := sum_le_sum (s := univ) fun i _ => ht.lTangent i
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum] at ha
    rw [mul_sub,meanCoordinate_spec (by linarith)]
    unfold ℓ u z
    rw [← mul_sum]
    linarith only [ha]
  have he : n * (ℓ-meanCoordinate (avg D K)) * s.b.beta ≤ s.b.slope*s.b.delta := by
    have hu' : 0 ≤ u := hu
    have hslope : 0 ≤ s.b.slope := hu.trans h.slope
    have hβ' : s.b.beta ≤ β*(1+K*u) :=
      h.beta.trans (le_mul_of_one_le_right hb'.le (by nlinarith))
    apply (mul_le_mul_of_nonneg_right h₂ hb.le).trans
    rcases le_total z 0 with hz | hz
    · exact (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hu hz) hb.le).trans
        (mul_nonneg hslope hδ)
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hβ' hz) hu',
      mul_le_mul_of_nonneg_left h₁ hu',mul_le_mul_of_nonneg_right h.slope hδ]
  refine ⟨hp,hcap,?_,he,center_error hs h ht hcap hx⟩
  by_contra! hbad
  have hl : s.b.root - 0.70 ≤ ℓ - meanCoordinate (avg D K) :=
    sub_le_sub h.lower hbad.le
  have h₃ : 41 * (s.b.root - 0.70)*s.b.beta > s.b.slope*s.b.delta ∧ 0 ≤ s.b.root-0.70 := by
    cases s <;> norm_num [Strip.b]
  exact h₃.1.not_ge ((mul_le_mul_of_nonneg_right
    (mul_le_mul hn hl h₃.2 (by linarith : 0 ≤ (n:ℝ))) hb.le).trans he)

lemma actual_form (B : Basis (Fin n) ℝ E) (d a : ℝ) :
    gramQuadratic (chamberDeformation B d a) d a = basisForm B := by
  funext w
  simp only [gramQuadratic,chamber_gram,basisForm,← real_inner_self_eq_norm_sq]
  conv_rhs => lhs; rw [Basis.equivFun_symm_apply B w]
  rw [sum_inner]
  simp only [real_inner_smul_left]

lemma regular_form (hs : s.Covers n K) :
    gramQuadratic (0 : Operator (Fin n)) d₀ a₀ = regularForm n K := by
  obtain ⟨_,_,_,_,_,_,hda,_⟩ := hs.bounds
  funext w
  rw [regular_quadratic,show d₀ = 1-a₀ by linarith]
  rfl

/-- Centroid control (C6) for both actual and regular angular laws. -/
theorem controls (hs : s.Covers n K) (h : Center s n K c t)
    (hm : SignedCondition B r) (he : K = n*cos r^2) (hu : ∀ i, ‖B i‖ = 1)
    (hprice : price (basisForm B) ≤ regularPrice n K) :
    Control s D₀ K c t ∧ Control s (0 : Operator (Fin n)) K c t := by
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  obtain ⟨hn,hk,hkn,hd,_,_,_,hda,_⟩ := hs.bounds
  have hn' : 3 < (n:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hk₀ := zero_lt_one.trans hk
  have hM := chamber_signed hm he d₀ a₀
  have hb : SignedSurvival.mean B K = radialScale n • avg D₀ K := by
    funext i
    rw [SignedSurvival.mean,SignedSurvival.matrix_eq B d₀ a₀]
    simp_rw [mul_comm _ (density _ _ _)]
    exact (angularW_coordinate_mean hM hn₀ hk₀ i).2
  have hv := SignedSurvival.centroid_survival
    (show Signed (SignedSurvival.matrix B) K by rwa [SignedSurvival.matrix_eq B d₀ a₀])
    hk₀ hb d₀ a₀
  constructor
  · have ht := actual_tangents hn' hu hm hk₀ he h.band h.equation h.pos
    apply control hs h hM (x := tangentCoordinate (gram D₀ d₀ a₀) K (tangentRoot n K t) (avg D₀ K)) _ hv
    · rw [actual_form]
      have hg := rayMean_gap B (by exact_mod_cast (show 1 < (n:ℝ) by linarith))
        hk₀ hkn c (tangentValue n c t)
      linarith only [hg,h.regular,mul_nonpos_of_nonneg_of_nonpos h.pos.le (sub_nonpos.mpr hprice)]
    unfold p
    rw [actual_form]
    exact ht
  · have ht := regular_tangents hn' hk hkn h.band h.equation h.pos
    have hM₀ : Signed (gram (0 : Operator (Fin n)) d₀ a₀) K :=
      regular_signed hd.le (by rwa [Fintype.card_fin])
    apply control hs h hM₀ (x := tangentCoordinate (gram 0 d₀ a₀) K (tangentRoot n K t)
      (avg (0 : Operator (Fin n)) K)) _ (regular_survival hn₀ hk₀ hd.le hda)
    · rw [regular_form hs]
      exact h.regular
    unfold p
    rw [regular_form hs]
    exact ht

def Strip.ratio : Strip → ℝ
  | .first => 5/2
  | .second => 2
  | .third => 7/4

def Strip.reverse (s : Strip) : ℝ := if s = .third then 0.38 else 2

def Strip.r₂ (s : Strip) : ℝ := if s = .third then 1 else 5/2

def energySq (D : Operator (Fin n)) (K : ℝ) :=
  energy (gram D (regularD n K) (regularA n K)) K D

/-- (C9) and the second-moment part of (C12). The reverse entropy on
strip III is charged at .38 instead of .35. No triangular transport map
is needed, and the sharper energy ratios leave slack in this charge. -/
structure Small (s : Strip) (D : Operator (Fin n)) (K : ℝ) : Prop where
  reg : energy (gram 0 (regularD n K) (regularA n K)) K D ≤ s.ratio * energySq D K
  rows : ∑ i, (D 1 i)^2 ≤ s.b.row^2 * energySq D K
  entropy : let ρ := density (gram D (regularD n K) (regularA n K)) K
            let τ := density (gram (0 : Operator (Fin n)) (regularD n K) (regularA n K)) K
            (∫ w, τ w * log (τ w / ρ w) ∂orthant (Fin n)) ≤ s.reverse * energySq D K
  sq : let τ := density (gram (0 : Operator (Fin n)) (regularD n K) (regularA n K)) K
       (∑ i, ∫ w, exitH D (regularD n K) (regularA n K) i w ^ 2 * τ w ∂orthant (Fin n)) ≤
          s.r₂^2 * energySq D K

theorem change (hs : s.Covers n K) (hm : Signed (gram D d₀ a₀) K)
    (hsym : SymmetricDeformation D) (hz : ZeroDiagonal D)
    (havg : 0.70 ≤ meanCoordinate (avg (0 : Operator (Fin n)) K)) :
    let ρ := density (gram D d₀ a₀) K
    let τ := density (gram (0 : Operator (Fin n)) d₀ a₀) K
    2*K*d₀ * hellingerSq ρ τ ≤ energySq D K ∧
      (energySq D K ≤ s.b.q₀^2 → Small s D K) := by
  intro ρ τ
  obtain ⟨hn,hk,_,hd,_,ha,_,hda,hkd⟩ := hs.bounds
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hn' : 0 < (Fintype.card (Fin n):ℝ) := by rwa [Fintype.card_fin]
  have hk₀ := zero_lt_one.trans hk
  have he : d₀ + (Fintype.card (Fin n):ℝ)*a₀ = K := by rwa [Fintype.card_fin]
  have hreg := regular_signed hd.le he
  have h := density_law hm (gram_continuous D d₀ a₀) hk₀ hn' D
  have h₀ := density_law hreg (gram_continuous 0 d₀ a₀) hk₀ hn' D
  have hq : 0 ≤ energySq D K := h.nonneg
  have hell := hellinger_le h h₀ (mul_pos hk₀ hd).le
    (gaussian_forward_entropy hm hsym hn' hk₀ hd ha he)
  refine ⟨hell,fun hsmall => ?_⟩
  have hnumer : 0 < s.b.kd ∧ 0 < s.b.q₀^2/(2*s.b.kd) ∧ 1 < s.ratio ∧
      24*(s.b.q₀^2/(2*s.b.kd))*(1+s.ratio^2) ≤ (s.ratio-1)^2 ∧
      s.ratio ≤ (40/41*0.70)^2 * s.b.row^2 ∧
      1+s.ratio ≤ 2*s.b.kd*s.reverse ∧
      s.ratio ≤ s.b.kd*(1-4/41)*s.r₂^2 := by
    cases s <;> norm_num [Strip.b,Strip.ratio,Strip.reverse,Strip.r₂]
  obtain ⟨hkdp,hz',hr,hineq,hrow,hrev,hsq⟩ := hnumer
  have hdist : hellingerSq ρ τ ≤ s.b.q₀^2/(2*s.b.kd) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hp : 0 ≤ hellingerSq ρ τ := integral_nonneg fun _ => sq_nonneg _
    change 2*K*d₀ * hellingerSq ρ τ ≤ energySq D K at hell
    linarith only [hell,hsmall,mul_le_mul_of_nonneg_right hkd hp]
  have hstar : energy (gram 0 d₀ a₀) K D ≤ s.ratio * energySq D K :=
    energy_ratio h h₀ (gram_fourth hm hk₀ hn' D) (gram_fourth hreg hk₀ hn' D)
      hz' hdist hr hineq
  refine ⟨hstar,?_,?_,?_⟩
  · have hmean := regular_mean_of_angularMean hreg hn₀ hk₀
      (meanCoordinate_spec hn₀ (avg (0 : Operator (Fin n)) K))
    have hrow' := energy_mean h₀ hmean
    have hp := mul_le_mul (scale_lower hn) havg (by norm_num)
      ((by norm_num : (0:ℝ) ≤ 40/41).trans (scale_lower hn))
    apply le_of_mul_le_mul_left _ (by norm_num : 0 < (40/41*0.70:ℝ)^2)
    linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp 2)
      (sum_nonneg (s := univ) (fun i => fun _ => sq_nonneg (D 1 i))),
      hrow',hstar,mul_le_mul_of_nonneg_right hrow hq]
  · have hrev' := gaussian_reverse_entropy hm hsym hn' hk₀ hd ha he
    apply le_of_mul_le_mul_left _ (show 0 < 2*K*d₀ by positivity)
    have hrev₀ : 0 ≤ s.reverse := by cases s <;> norm_num [Strip.reverse]
    unfold energySq at *
    linarith only [hrev',hstar,mul_le_mul_of_nonneg_right hrev hq,
      mul_le_mul_of_nonneg_right hkd (mul_nonneg hrev₀ hq)]
  · have h4 : 1-4/41 ≤ 1-4/(n:ℝ) := sub_le_sub_left
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn) _
    have hkd' := mul_le_mul hkd h4 (by norm_num) (mul_pos hk₀ hd).le
    have hh := exitH_energy hsym hz hd ha hda hk₀ hn
    apply le_of_mul_le_mul_left _ (show 0 < K*d₀*(1-4/(n:ℝ)) from
      mul_pos (mul_pos hk₀ hd) (by linarith))
    linarith only [hh,hstar,mul_le_mul_of_nonneg_right hsq hq,
      mul_le_mul_of_nonneg_right hkd' (mul_nonneg (sq_nonneg s.r₂) hq)]

def eta (s : Strip) (D : Operator (Fin n)) (K : ℝ) :=
  if energySq D K ≤ s.b.q₀^2 then (0.001 : ℝ) else 0

private def bracket (s : Strip) :=
  s.b.jRoot + (s.b.cj + 0.001*s.b.theta*s.b.row)*s.b.qRoot

private lemma constants (s : Strip) :
    0 < s.b.theta ∧ s.b.theta < 1 ∧ 0 < s.b.row ∧ 0 ≤ s.b.cL ∧
    0 < s.b.cj ∧ 0 < s.b.jRoot ∧ 0 < s.b.qRoot ∧ 0 ≤ s.b.ap ∧
    0 < s.b.av ∧ 0 < s.b.aj ∧ 5*s.b.av*(1+s.b.ap*s.b.cap) ≤ s.b.cq ∧
    s.b.cq ≤ s.b.qRoot^2 ∧ s.b.aj*(1+s.b.ap*s.b.cap) ≤ s.b.jRoot^2 ∧
    s.b.cL*s.b.cq < 1 ∧
    bracket s ^ 2 < 4*s.b.theta*(1-s.b.theta)*(s.b.floor-0.001)*(1-s.b.cL*s.b.cq) := by
  cases s <;> norm_num [bracket,Strip.b]

private lemma complete (hs : s.Covers n K) (hm : Signed (gram D d₀ a₀) K)
    (w : Fin n → ℝ) (m : ℝ) :
    0 ≤ (∑ i, (w i-m+s.b.theta*D w i)^2) +
      4*s.b.theta*(1-s.b.theta)*m*(∑ i, D w i) := by
  obtain ⟨hn,_,_,hd,hd',_,_,hda,_⟩ := hs.bounds
  have h := signed_shift hm hd.le (by rwa [Fintype.card_fin])
    (by rw [Fintype.card_fin];linarith) w m
  have h' := mul_le_mul_of_nonneg_right hd' (sum_nonneg (s := univ) fun i _ => sq_nonneg (w i-m))
  let θ := s.b.theta
  have he : (∑ i, (w i-m+θ*D w i)^2)+4*θ*(1-θ)*m*(∑ i,D w i) =
      (∑ i, ((1-2*θ)*(w i-m)-θ*D w i)^2) +
        4*θ*(1-θ)*((∑ i, w i*D w i)+∑ i, (w i-m)^2) := by
    simp only [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he]
  obtain ⟨hθ,hθ',_⟩ := constants s
  exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
    (mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hθ'.le)) (by linarith only [h,h']))

/-- Numerical absorption of the two cones with the actual deformation
energy. A strict sign survives on all three strips, including the last. -/
theorem absorb (hs : s.Covers n K) (hm : Signed (gram D d₀ a₀) K)
    (hsym : SymmetricDeformation D) (hz : ZeroDiagonal D) (hne : D ≠ 0)
    (h₀ : Control s (0 : Operator (Fin n)) K c t) (h : Control s D K c t)
    {P ξ J : Fin n → ℝ} {m L : ℝ} (hfloor : s.b.floor ≤ m)
    (hP : ∀ i, 0 ≤ P i)
    (hV : ∀ i, angularAbsMean D d₀ a₀ K D i ^ 2 ≤ s.b.av*(1+s.b.ap*p D K c t i)*P i)
    (hJ : ∀ i, J i ^ 2 ≤ s.b.aj*(1+s.b.ap*p D K c t i)*P i)
    (hj : ∑ i, (ξ i - m + s.b.theta * D ξ i - J i)^2 ≤ s.b.cj^2 * energySq D K)
    (hl : -(s.b.cL*energySq D K) - 0.2*eta s D K*(∑ i, D 1 i) ≤ L) :
    0 < (∑ i, P i) + L + ∑ i, D ξ i := by
  obtain ⟨hn,hk,_,hd,_,_,_,hda,_⟩ := hs.bounds
  obtain ⟨hθ,hθ',hr,hcL,hcj,hj₀,hq₀,ha,hav,haj,hcq,hq₂,hj₂,hcost,hstrict⟩ := constants s
  have hk' := zero_lt_one.trans hk
  have hn' : 0 < (n:ℝ) := by linarith
  have hn'' : 0 < (Fintype.card (Fin n):ℝ) := by rwa [Fintype.card_fin]
  let Q := energySq D K
  let S := ∑ i, P i
  let e := eta s D K
  let θ := s.b.theta
  have hQ : 0 < Q := energy_pos hm (gram_continuous D d₀ a₀) hk' hn'' hne
  have hS : 0 ≤ S := sum_nonneg fun _ _ => hP _
  have hv := angular_moment (density_law hm (gram_continuous D d₀ a₀) hk' hn'' D)
    ((by norm_num : (0:ℝ) ≤ 40/41).trans (scale_lower hn)) (radialScale_bounds hn').2
    (angularW_abs_mean hm hn' hk' D) (gram_symmetric_moment hm hk' hn'' D)
  have one {z : Fin n → ℝ} {a : ℝ} (ha' : 0 < a)
      (hz' : ∀ i, z i^2 ≤ a*(1+s.b.ap*p D K c t i)*P i) :
      ∑ i, z i^2 ≤ a*(1+s.b.ap*s.b.cap)*S := by
    unfold S
    rw [mul_sum]
    refine sum_le_sum fun i _ => (hz' i).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left ?_ ha) _) ha'.le) (hP i))
    exact (single_le_sum (f := p D K c t) (fun _ _ => h.nonneg _) (mem_univ i)).trans h.cap
  have hqc : Q ≤ s.b.cq*S := by
    refine hv.trans ((mul_le_mul_of_nonneg_left (one hav hV) (by norm_num : (0:ℝ) ≤ 5)).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right hcq hS]
  have hs' : 0 < S := pos_of_mul_pos_right (hQ.trans_le hqc)
    ((by cases s <;> norm_num [Strip.b]) : 0 ≤ s.b.cq)
  have hrow : ∑ i, (-(θ*e)*D 1 i)^2 ≤ (0.001*θ*s.b.row)^2 * Q := by
    simp only [mul_pow,neg_sq,← mul_sum,e,eta]
    split_ifs with hsmall
    · have hh := ((change hs hm hsym hz h₀.low).2 hsmall).rows
      unfold Q
      linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg θ)]
    norm_num; positivity
  let j := fun i => ξ i - m + θ * D ξ i - J i
  let y := fun i => -(θ*e)*D 1 i
  have hsmall := combine hcj (show 0 < 0.001*θ*s.b.row by unfold θ; positivity)
    (x := j) (y := y) hj hrow
  have hh : ∑ i, (j i + y i)^2 ≤ ((s.b.cj+0.001*θ*s.b.row)*s.b.qRoot)^2*S := by
    refine hsmall.trans ?_
    rw [mul_pow,mul_assoc _ (s.b.qRoot^2)]
    exact mul_le_mul_of_nonneg_left (hqc.trans (mul_le_mul_of_nonneg_right hq₂ hS)) (sq_nonneg _)
  have htotal := combine hj₀
    (show 0 < (s.b.cj+0.001*θ*s.b.row)*s.b.qRoot by unfold θ; positivity)
    ((one haj hJ).trans (mul_le_mul_of_nonneg_right hj₂ hS)) hh
  let w := ξ - e • (1 : Fin n → ℝ)
  have htot : ∑ i, (w i-(m-e)+θ*D w i)^2 ≤ bracket s ^ 2 * S := by
    refine le_trans (le_of_eq (sum_congr rfl ?_)) htotal
    intro i _
    simp only [w,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,j,y]
    ring
  have ht := complete hs hm w (m-e)
  have hu : 0 ≤ ∑ i, D 1 i := by
    simpa using signed_shift hm hd.le (by rwa [Fintype.card_fin]) hn'' 1 1
  have he : 0 ≤ e ∧ e ≤ 0.001 := by unfold e eta; split <;> norm_num
  have h1 : 0 < 4*θ*(1-θ) := mul_pos (by unfold θ;positivity) (sub_pos.mpr hθ')
  have h2 : 0 < m-e := by
    have : 0.001 < s.b.floor := by cases s <;> norm_num [Strip.b]
    linarith
  have h3 : bracket s ^ 2 < 4*θ*(1-θ)*(m-e)*(1-s.b.cL*s.b.cq) :=
    hstrict.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (by linarith : s.b.floor-0.001 ≤ m-e) h1.le) (sub_nonneg.mpr hcost.le))
  have h4 : 0 < (1-s.b.cL*s.b.cq)*S + ∑ i, D w i := by
    apply pos_of_mul_pos_right _ (mul_pos h1 h2).le
    unfold θ at *
    linarith only [ht,htot,mul_lt_mul_of_pos_right h3 hs']
  have hw : (∑ i, D w i) = (∑ i, D ξ i) - e*(∑ i,D 1 i) := by
    simp only [w,map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum]
  rw [hw] at h4
  change 0 < S + L + ∑ i,D ξ i
  change -(s.b.cL*Q) - 0.2*e*(∑ i,D 1 i) ≤ L at hl
  linarith only [hl,h4,mul_le_mul_of_nonneg_left hqc hcL,mul_nonneg he.1 hu]

open ConeTransfer

structure Fields where
  H : ℝ → ℝ
  C : ℝ → ℝ
  b : ℝ → ℝ
  F : ℝ → ℝ
  g : ℝ → ℝ
  j : ℝ → ℝ
  hH : Continuous H
  hC : Continuous C
  hb : Continuous b
  hF : Continuous F
  hg : Continuous g
  hj : Continuous j

namespace Fields
variable (φ : Fields)

def cost (n : ℕ) (K c T x : ℝ) :=
  tangentValue n c x - rayAverage n x fun y =>
    let S := rayS n K T x y
    let V := rayV n K T x * angularZ n x y
    (S - rayY n K x y) * φ.H S + V * φ.C S + (φ.F T + φ.g T * V)

def aux (s : Strip) (n : ℕ) (K T x : ℝ) :=
  rayAverage n x fun y =>
    let S := rayS n K T x y
    let V := rayV n K T x * angularZ n x y
    rayY n K x y * φ.C S - φ.b S + s.b.theta * (V * φ.C S) - φ.j T

/-- The diagonal identity and the two scalar Hessian/cone tests (C4).
Only feasible pairs of exit parameters need to be checked. -/
structure Tests (s : Strip) (n : ℕ) (K c t : ℝ) : Prop where
  diagonal : ∀ T ∈ Set.Icc (0:ℝ) 1, φ.cost n K c T ((n * regularA n K / √K) * T) = 0
  cones : ∀ T ∈ Set.Icc (0:ℝ) 1, ∀ x : ℝ, x^2 < n →
    T ≤ √K*x/n + √((1-K/n)*(1-x^2/n)) → T ≤ 1-(√K-x)^2/(2*n) →
    let P := φ.cost n K c T x
    let p := rayExcess n K c t x
    0 ≤ P ∧ (rayV n K T x * (angularN n x / angularM n x))^2 ≤ s.b.av*(1+s.b.ap*p)*P ∧
      (φ.aux s n K T x)^2 ≤ s.b.aj*(1+s.b.ap*p)*P
  center : ∀ x ∈ Set.Icc (0:ℝ) 1, |φ.j x| ≤ 0.005
  support : ∃ b₀ b₁ : ℝ, 0 ≤ b₁ ∧
    b₁ * s.b.slope * s.b.delta ≤ (b₀-s.b.floor-0.005) * n * s.b.beta ∧
    ∀ x ∈ Set.Icc (0:ℝ) 1, b₀ + b₁*(x-tangentRoot n K t) ≤ φ.b x

def diag (D : Operator (Fin n)) (K : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  let d := regularD n K
  let a := regularA n K
  let T := exitT D d a K i w
  φ.F T + φ.g T * D (angularW D d a K w) i

def correction (D : Operator (Fin n)) (K : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  let d := regularD n K
  let a := regularA n K
  let S := angularS D d a K w
  let W := angularW D d a K w
  (S-W i)*φ.H S + D W i * φ.C S + φ.diag D K i w

def auxCorrection (s : Strip) (D : Operator (Fin n)) (K : ℝ) (i : Fin n) (w : Fin n → ℝ) :=
  let d := regularD n K
  let a := regularA n K
  let S := angularS D d a K w
  let W := angularW D d a K w
  W i*φ.C S - φ.b S + s.b.theta*(D W i * φ.C S) - φ.j (exitT D d a K i w)

def P (D : Operator (Fin n)) (K c : ℝ) (i : Fin n) :=
  c * rayMean (gramQuadratic D (regularD n K) (regularA n K)) i - mean D K (φ.correction D K i)

def J (s : Strip) (D : Operator (Fin n)) (K : ℝ) (i : Fin n) :=
  mean D K (φ.auxCorrection s D K i)

def jMean (D : Operator (Fin n)) (K : ℝ) (i : Fin n) :=
  mean D K (fun w => φ.j (exitT D (regularD n K) (regularA n K) K i w))

def loss (D : Operator (Fin n)) (K : ℝ) :=
  (∑ i, mean D K (φ.diag D K i)) - ∑ i, mean 0 K (φ.diag (0 : Operator (Fin n)) K i)

variable (g : Geometry D K)
include g

private lemma exit {f : ℝ → ℝ} (hf : Continuous f) (i : Fin n) :
    Good (fun w => f (exitT D d₀ a₀ K i w)) := by
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).bddAbove_image
    hf.abs.continuousOn
  exact exit_good g hf.measurable (M := M) (fun x hx => hM ⟨x,hx,rfl⟩) i

private lemma good_diag (i : Fin n) : Good (φ.diag D K i) := by
  have hd := D.continuous_of_finiteDimensional
  exact (exit g φ.hF i).add ((exit g φ.hg i).mul
    (angular_good g (f := fun z => D z i) (by fun_prop)))

private lemma good_corr (i : Fin n) : Good (φ.correction D K i) := by
  have hd := D.continuous_of_finiteDimensional
  have hH := φ.hH
  have hC := φ.hC
  exact (angular_good g (f := fun z =>
    ((∑ j,z j)/n-z i)*φ.H ((∑ j,z j)/n) + D z i*φ.C ((∑ j,z j)/n)) (by fun_prop)).add
      (φ.good_diag g i)

private lemma good_aux (s : Strip) (i : Fin n) : Good (φ.auxCorrection s D K i) := by
  have hd := D.continuous_of_finiteDimensional
  have hb := φ.hb
  have hC := φ.hC
  exact (angular_good g (f := fun z =>
    z i*φ.C ((∑ j,z j)/n) - φ.b ((∑ j,z j)/n) + s.b.theta*(D z i*φ.C ((∑ j,z j)/n)))
    (by fun_prop)).sub (exit g φ.hj i)

private lemma ray_cost {i : Fin n} {w : Fin n → ℝ} (hw : Deleted i w) (c : ℝ) :
    tangentValue n c (exitX D d₀ a₀ K i w) - cond D K i w (φ.correction D K i) =
      φ.cost n K c (exitT D d₀ a₀ K i w) (exitX D d₀ a₀ K i w) := by
  unfold cost ConeTransfer.cond rayAverage
  congr 2
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Set.Ioi (0:ℝ)) from measurableSet_Ioi)] with y hy
  obtain ⟨hT,hY,_,hS,hV⟩ := ray_coords g hw hy
  dsimp only [correction,diag]
  rw [hT,hY,hS,hV]

private lemma ray_aux {i : Fin n} {w : Fin n → ℝ} (hw : Deleted i w) (s : Strip) :
    cond D K i w (φ.auxCorrection s D K i) =
      φ.aux s n K (exitT D d₀ a₀ K i w) (exitX D d₀ a₀ K i w) := by
  unfold aux ConeTransfer.cond rayAverage
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume)
    (show MeasurableSet (Set.Ioi (0:ℝ)) from measurableSet_Ioi)] with y hy
  obtain ⟨hT,hY,_,hS,hV⟩ := ray_coords g hw hy
  dsimp only [auxCorrection]
  rw [hT,hY,hS,hV]

private lemma perspective (i : Fin n) {U G Y : Stat n} (hU : Good U) (hG : Good G)
    (hY : Good Y) (c α : ℝ) {a : ℝ} (ha : 0 < a)
    (hc : ∀ w, Deleted i w →
      let f := tangentValue n c (exitX D d₀ a₀ K i w)
      let p := f - cond D K i w G
      0 ≤ p ∧ cond D K i w Y ^ 2 ≤ α * (1 + a*p) * (f - cond D K i w U)) :
    let f := c * rayMean (gramQuadratic D d₀ a₀) i
    mean D K Y ^ 2 ≤ α * (1 + a * (f - mean D K G)) * (f - mean D K U) := by
  let l := a/2
  have hl : 0 < l := half_pos ha
  have he (f y x : ℝ) :
      α/l*(1+2*(l*f-l*x))*(l*f-l*y) = α*(1+a*(f-x))*(f-y) := by
    unfold l
    field_simp
  have h := weighted g i ((Good.const l).mul hU) ((Good.const l).mul hG) hY (l*c) (α/l) (by
    intro w hw
    have hv : tangentValue n (l*c) (exitX D d₀ a₀ K i w) =
        l*tangentValue n c (exitX D d₀ a₀ K i w) := by unfold tangentValue; ring
    dsimp only
    rw [hv,cond_mul,cond_mul,he]
    exact ⟨by rw [← mul_sub]; exact mul_nonneg hl.le (hc w hw).1,(hc w hw).2⟩)
  dsimp only at h ⊢
  rw [mean_mul,mean_mul,mul_assoc l c,he] at h
  exact h

theorem cones (h : Center s n K c t) (tests : φ.Tests s n K c t) (i : Fin n) :
    0 ≤ φ.P D K c i ∧
      angularAbsMean D d₀ a₀ K D i ^2 ≤ s.b.av*(1+s.b.ap*p D K c t i)*φ.P D K c i ∧
      φ.J s D K i ^2 ≤ s.b.aj*(1+s.b.ap*p D K c t i)*φ.P D K c i := by
  let U := φ.correction D K i
  let G := adjustment D K c t i
  let V := fun w => |D (angularW D d₀ a₀ K w) i|
  let Y := φ.auxCorrection s D K i
  have hh (w) (hw : Deleted i w) :
      let f := tangentValue n c (exitX D d₀ a₀ K i w)
      let p := f - cond D K i w G
      let P := f - cond D K i w U
      0 ≤ p ∧ 0 ≤ P ∧ cond D K i w V ^ 2 ≤ s.b.av*(1+s.b.ap*p)*P ∧
        cond D K i w Y ^ 2 ≤ s.b.aj*(1+s.b.ap*p)*P := by
    have hT := exitT_bounds g.signed g.pos hw.nonneg i
    have hX := ConeTransfer.band g hw
    have hproj := exit_projection g.signed g.symm g.diag g.da g.pos hw.nonneg i
    have htest := tests.cones _ hT _ (sub_pos.mp (SignedTangent.rad_pos g.hn hX)) hproj.2.1
      (hproj.2.1.trans hproj.2.2)
    dsimp only [U,G,V,Y]
    rw [φ.ray_cost g hw,φ.ray_aux g hw,ray_abs g hw,adjustment_cond g hw]
    exact ⟨rayExcess_nonneg g.dim g.pos h.band h.equation h.pos hX,htest⟩
  have hU := φ.good_corr g i
  have hG := adjustment_good g c t i
  have hd := D.continuous_of_finiteDimensional
  have hV : Good V := angular_good g (f := fun z => |D z i|) (by fun_prop)
  have ha : 0 < s.b.ap := by cases s <;> norm_num [Strip.b]
  have hv := perspective g i hU hG hV c _ ha (fun w hw => ⟨(hh w hw).1,(hh w hw).2.2.1⟩)
  have hj := perspective g i hU hG (φ.good_aux g s i) c _ ha
    (fun w hw => ⟨(hh w hw).1,(hh w hw).2.2.2⟩)
  dsimp only at hv hj
  rw [adjustment_mean g] at hv hj
  exact ⟨sub_nonneg.mpr (transfer g i hU c (fun w hw => sub_nonneg.mp (hh w hw).2.1)),hv,hj⟩

private lemma balance :
    (∑ i, mean D K (φ.correction D K i)) =
      (∑ i, mean D K (φ.diag D K i)) + ∑ i, D (angularXi D d₀ a₀ K φ.C) i := by
  let S := angularS D d₀ a₀ K
  let W := angularW D d₀ a₀ K
  let A := fun i w => (S w-W w i)*φ.H (S w)
  let Z := fun i w => D (W w) i*φ.C (S w)
  have hd := D.continuous_of_finiteDimensional
  have hH := φ.hH
  have hC := φ.hC
  have hA (i) : Good (A i) := angular_good g
    (f := fun z => ((∑ j,z j)/n-z i)*φ.H ((∑ j,z j)/n)) (by fun_prop)
  have hZ (i) : Good (Z i) := angular_good g
    (f := fun z => D z i*φ.C ((∑ j,z j)/n)) (by fun_prop)
  have he (i) : mean D K (φ.correction D K i) = mean D K (A i) +
      D (angularXi D d₀ a₀ K φ.C) i + mean D K (φ.diag D K i) := by
    change mean D K (fun w => A i w + Z i w + φ.diag D K i w) = _
    rw [mean_add g ((hA i).add (hZ i)) (φ.good_diag g i),mean_add g (hA i) (hZ i)]
    exact congrArg (fun v => mean D K (A i)+v+mean D K (φ.diag D K i))
      (angularXi_image g.signed g.hn g.pos φ.hC i)
  have hz : ∑ i, mean D K (A i) = 0 := by
    unfold mean
    rw [← integral_finsetSum _ (fun i _ => mean_int g (hA i))]
    have hzero (w) : ∑ i, A i w * density (gram D d₀ a₀) K w = 0 := by
      simp only [A,← sum_mul,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        S,angularS,W,mul_div_cancel₀ _ g.hn.ne',sub_self,zero_mul]
    simp only [hzero,integral_zero]
  simp only [he,sum_add_distrib,hz,zero_add]
  exact add_comm _ _

private lemma residual (s : Strip) (i : Fin n) :
    let ξ := angularXi D d₀ a₀ K φ.C
    φ.J s D K i = ξ i - angularB₀ D d₀ a₀ K φ.b + s.b.theta * D ξ i - φ.jMean D K i := by
  intro ξ
  let S := angularS D d₀ a₀ K
  let W := angularW D d₀ a₀ K
  let A := fun w => W w i*φ.C (S w)
  let Y := fun w => φ.b (S w)
  let Z := fun w => D (W w) i*φ.C (S w)
  let U := fun w => φ.j (exitT D d₀ a₀ K i w)
  have hd := D.continuous_of_finiteDimensional
  have hb := φ.hb
  have hC := φ.hC
  have hA : Good A := angular_good g (f := fun z => z i*φ.C ((∑ j,z j)/n)) (by fun_prop)
  have hY : Good Y := angular_good g (f := fun z => φ.b ((∑ j,z j)/n)) (by fun_prop)
  have hZ : Good Z := angular_good g (f := fun z => D z i*φ.C ((∑ j,z j)/n)) (by fun_prop)
  have hU : Good U := exit g φ.hj i
  have sub {X V : Stat n} (hX : Good X) (hV : Good V) :
      mean D K (fun w => X w - V w) = mean D K X - mean D K V := by
    simp only [mean,sub_mul,integral_sub (mean_int g hX) (mean_int g hV)]
  change mean D K (fun w => A w-Y w+s.b.theta*Z w-U w) = _
  rw [sub ((hA.sub hY).add ((Good.const _).mul hZ)) hU,
    mean_add g (hA.sub hY) ((Good.const _).mul hZ),sub hA hY,mean_mul]
  have he : mean D K Z = D ξ i := angularXi_image g.signed g.hn g.pos φ.hC i
  rw [he]
  rfl

omit g

lemma regular_geometry (hs : s.Covers n K) :
    Geometry (0 : Operator (Fin n)) K := by
  obtain ⟨hn,hk,hkn,hd,_,ha,hda,he,_⟩ := hs.bounds
  refine ⟨by linarith,by linarith,regular_signed hd.le (by rwa [Fintype.card_fin]),
    by intro u v; simp,by intro i; simp,?_,?_⟩
  · intro w hw
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw
    have hsum : 0 < ∑ i, w i ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
    rw [regular_quadratic]
    positivity
  rw [regular_form hs]
  exact regular_integrable (by exact_mod_cast (show 1 < (n:ℝ) by linarith))
    (zero_lt_one.trans hk) hkn

lemma regular_price (hs : s.Covers n K) (tests : φ.Tests s n K c t) :
    (∑ i, mean 0 K (φ.diag (0 : Operator (Fin n)) K i)) =
      ∑ i, c * rayMean (regularForm n K) i := by
  have h₀ := regular_geometry hs
  have ha := φ.balance h₀
  simp only [LinearMap.zero_apply,Pi.zero_apply,sum_const_zero,add_zero] at ha
  rw [← ha,← regular_form hs]
  refine sum_congr rfl fun i _ => transfer_eq h₀ i (φ.good_corr h₀ i) c ?_
  intro w hw
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [φ.ray_cost h₀ hw,regular_exitX _ _ h₀.pos]
  exact tests.diagonal _ (exitT_bounds h₀.signed h₀.pos hw.nonneg i)

private lemma floor (g : Geometry D K) (tests : φ.Tests s n K c t) (h : Control s D K c t)
    {z : ℝ} (hz : -0.005 ≤ z) : s.b.floor ≤ angularB₀ D d₀ a₀ K φ.b + z := by
  obtain ⟨b₀,b₁,hb,h₁,h₂⟩ := tests.support
  have hv := angularB₀_support g.signed g.hn g.pos φ.hb
    (meanCoordinate_spec g.hn (avg D K)) h₂
  have hβ : 0 < s.b.beta := by cases s <;> norm_num [Strip.b]
  have hl : s.b.floor ≤ b₀+b₁*(meanCoordinate (avg D K)-tangentRoot n K t)-0.005 := by
    apply le_of_mul_le_mul_left _ (mul_pos g.hn hβ)
    linarith only [h₁,mul_le_mul_of_nonneg_left h.deficit hb]
  linarith only [hz,hl,hv]

/-- The two estimates of (C8), explicitly on the angular laws. -/
structure Transport (s : Strip) (D : Operator (Fin n)) (K : ℝ) : Prop where
  j : (∑ i, (φ.jMean D K i - φ.jMean (0 : Operator (Fin n)) K i)^2) ≤
    s.b.cj^2 * energySq D K
  L : -(s.b.cL * energySq D K) - 0.2*eta s D K*(∑ i, D 1 i) ≤ φ.loss D K

private lemma shift (hs : s.Covers n K) (tests : φ.Tests s n K c t) :
    ∃ z : ℝ, -0.005 ≤ z ∧ ∀ i, φ.jMean (0 : Operator (Fin n)) K i = z := by
  have g₀ := regular_geometry hs
  let i : Fin n := ⟨0,by exact_mod_cast g₀.hn⟩
  have he (k : Fin n) : φ.jMean (0 : Operator (Fin n)) K k =
      φ.jMean (0 : Operator (Fin n)) K i := by
    have h := regular_density_perm d₀ a₀ K (Equiv.swap k i) (fun w => exitField 0 d₀ a₀ K φ.j w i)
    dsimp only at h
    simp only [exitField_perm,Equiv.swap_apply_right,mul_comm (density _ _ _)] at h
    exact h
  refine ⟨_,?_,he⟩
  have h := density_law g₀.signed (gram_continuous 0 d₀ a₀) g₀.pos
    (by rw [Fintype.card_fin];exact g₀.hn) 0
  rw [← mean_const g₀ (-0.005)]
  refine integral_mono_ae (mean_int g₀ (Good.const _)) (mean_int g₀ (exit g₀ φ.hj i)) ?_
  filter_upwards [ae_restrict_mem (μ := volume)
    (measurableSet_Ici (a := (0 : Fin n → ℝ)))] with w hw
  exact mul_le_mul_of_nonneg_right
    (abs_le.mp (tests.center _ (exitT_bounds g₀.signed g₀.pos hw i))).1 (h.pos w).le

theorem strict_price (hs : s.Covers n K) (h : Center s n K c t)
    (tests : φ.Tests s n K c t)
    (hm : SignedCondition B r) (he : K = n*cos r^2) (hu : ∀ i, ‖B i‖ = 1)
    (hne : ¬ RegularChamber B K)
    (ht : Geometry D₀ K → Control s D₀ K c t → Control s (0 : Operator (Fin n)) K c t →
      (energySq D₀ K ≤ s.b.q₀^2 → Small s D₀ K) → φ.Transport s D₀ K) :
    regularPrice n K < price (basisForm B) := by
  by_contra! hprice
  have : FiniteDimensional ℝ E := B.finiteDimensional_of_finite
  obtain ⟨hn,hk,hkn,_,_,_,hda,_⟩ := hs.bounds
  have hn₁ : 1 < (n:ℝ) := by linarith
  have g : Geometry D₀ K :=
    ⟨by linarith,zero_lt_one.trans hk,chamber_signed hm he d₀ a₀,chamber_symmetric B d₀ a₀,
      chamber_zero_diagonal hu hda,chamber_quadratic_pos B d₀ a₀,
      by rw [actual_form];exact basis_integrable B⟩
  obtain ⟨hc,hc₀⟩ := controls hs h hm he hu hprice
  have hr := ht g hc hc₀ (change hs g.signed g.symm g.diag hc₀.low).2
  obtain ⟨z,hz,hz₀⟩ := φ.shift hs tests
  have hfloor := φ.floor g tests hc hz
  have hcones := φ.cones g h tests
  have hd : D₀ ≠ 0 := fun hD => chamber_nonregular hne hn₁ (by rw [hD])
  have hstrict := absorb hs g.signed g.symm g.diag hd hc₀ hc
    (ξ := angularXi D₀ d₀ a₀ K φ.C) hfloor (fun i => (hcones i).1)
    (fun i => (hcones i).2.1) (fun i => (hcones i).2.2) (by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hr.j
      intro i _
      rw [φ.residual g,hz₀]
      ring) hr.L
  have hg := rayMean_gap B (by exact_mod_cast hn₁) g.pos hkn c 0
  simp only [sub_zero] at hg
  unfold P loss at hstrict
  rw [sum_sub_distrib,φ.balance g,φ.regular_price hs tests,actual_form] at hstrict
  linarith only [hstrict,hg,mul_nonpos_of_nonneg_of_nonpos h.pos.le (sub_nonpos.mpr hprice)]

end Fields
end SphericalCovering.AngularLoss.Exterior
