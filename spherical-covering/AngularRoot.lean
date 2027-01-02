module

public import AngularRootTable
public import AngularBands
import all ExteriorRoots

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot
open Exterior Exterior.Axis Exterior.Axis.Certificate Exterior.Roots Real Set
open SignedTangent hiding b

variable {n : ℕ} {K t : ℝ} {R : Band} {s : Box}
local notation "H" => SignedTangent.H

private lemma domain {n : ℝ} (hr : R.Covers n K) :
    let w := Box.ofBand R
    n/41-1 ∈ Icc (w.lowerY:ℝ) w.upperY ∧ K ≤ w.maxK ∧
      0 < (w.gamma:ℝ)/1000 ∧ (w.gamma:ℝ)/1000 ≤ 1-R.row.center/n := by
  have hn : 0 < n := by linarith [hr.bounds.1]
  dsimp only
  rw [le_sub_comm,div_le_iff₀ hn]
  cases R <;> norm_num [Box.ofBand,Box.lowerY,Box.upperY,Box.maxK,Box.gamma,Band.Covers,
    Band.row,mem_Icc] at hr ⊢ <;> rcases hr with ⟨_,_,h⟩ <;> cases h <;>
    repeat' first | constructor | linarith

/-- The same log-derivative barriers bracket the actual threshold, without
using approximate roots or a transversality estimate. -/
theorem bracket (hr : R.Covers n K) (ht : t ∈ band n) (he : H n t = K * L n t) :
    t ∈ Ico 1.91 (((Box.ofBand R).right:ℝ)/1000) := by
  let y := (n:ℝ)/41-1
  let r := ((Box.ofBand R).right:ℝ)/1000
  obtain ⟨hy,hkr,_⟩ := domain hr
  have h₀ := Box.y_nonneg hy
  have hn : (n:ℝ) = 41*(1+y) := by unfold y; ring
  obtain ⟨hL,hR⟩ := Box.brackets hy hn
  have hn₃ : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hn₄ : 41 ≤ (n:ℝ) := by linarith [hr.bounds.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hk := hr.bounds.2.1
  have hk₀ : 0 < K := by linarith
  have hw := (Box.ofBand R).right_bounds
  have hsq : 5.5 < √(n:ℝ) := lt_sqrt_of_sq_lt (by linarith)
  have hlb : (1.91:ℝ) ∈ band n := ⟨by linarith,by linarith⟩
  have hr₀ : 0 ≤ r := by unfold r; linarith [hw.1]
  have hrb : r ∈ band n := ⟨by linarith,hw.2.trans_lt hsq⟩
  obtain ⟨_,el⟩ := Roots.flux_L hn₃ hlb
  obtain ⟨_,er⟩ := Roots.flux_L hn₃ hrb
  have hdl := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket hn₄ hlb (by norm_num) h₀ hn).2.2.1
    (rad_pos hp hlb).le
  have hdr := mul_le_mul_of_nonneg_left (Axis.Certificate.bracket hn₄ hrb hr₀ h₀ hn).2.2.2
    (rad_pos hp hrb).le
  have hd (z : ℝ) (hz : z ∈ band n) : 0 < d n z (logRate n n z) := by
    obtain ⟨hb,hf⟩ := Roots.flux_L hn₃ hz
    exact pos_of_mul_pos_right (hf ▸ mul_pos hb (L_pos hn₃ hz) : 0 < H n z*d n z (logRate n n z))
      (H_pos hn₃ hz).le
  constructor
  · by_contra! h
    have h₁ : b n 1.91 (logRate n n 1.91) ≤ K*d n 1.91 (logRate n n 1.91) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hk (hd _ hlb).le)
      unfold b d at hL ⊢
      linarith only [hL,hdl]
    have h₂ : H n 1.91 ≤ K*L n 1.91 := by
      apply le_of_mul_le_mul_right _ (hd _ hlb)
      linarith only [el,mul_le_mul_of_nonneg_right h₁ (L_pos hn₃ hlb).le]
    exact (H_strict hn₃ ht hlb h).not_ge (h₂.trans (he.symm ▸
      mul_le_mul_of_nonneg_left (order hn₃ ht hlb h.le).2.2 hk₀.le))
  · by_contra! h
    have h₁ : K*d n r (logRate n n r) < b n r (logRate n n r) := by
      refine lt_of_lt_of_le (mul_lt_mul_of_pos_right
        (show K < ((Box.ofBand R).maxK:ℝ)+0.000001 by linarith) (hd _ hrb)) ?_
      have hh : 1 ≤ ((Box.ofBand R).maxK:ℝ)+0.000001 := by linarith
      change (((Box.ofBand R).maxK:ℝ)+0.000001)*d n r (highQ.atX y r) ≤ b n r (highQ.atX y r) at hR
      unfold b d at hR ⊢
      linarith only [hR,hdr,mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hdr)]
    have h₂ : K*L n r < H n r := by
      apply lt_of_mul_lt_mul_right _ (hd _ hrb).le
      linarith only [er,mul_lt_mul_of_pos_right h₁ (L_pos hn₃ hrb)]
    have h₃ := order hn₃ hrb ht h
    linarith only [he,h₂,h₃.2.1,mul_le_mul_of_nonneg_left h₃.2.2 hk₀.le]

private lemma mono {n x p P q Q u v : ℝ} (hn : 41 ≤ n) (hx : 0 ≤ x)
    (hr : 0 < rad n x) (hp : 0 < p) (hq : 0 < q) (hg : 0 < (s.gamma:ℝ)/1000)
    (hu : p ≤ u) (hu' : u ≤ P) (hv : q ≤ v) (hv' : v ≤ Q)
    (h : s.Signs n x p P q Q) : s.Signs n x u u v v := by
  have hm : 0 < n-1 := by linarith
  have ha : 0 < a n x p := by unfold a; positivity
  have hd : 0 < d n x q := by unfold d; positivity
  have hb : 0 < b n x q := by unfold b; positivity
  have ha₁ : a n x p ≤ a n x u := by unfold a; gcongr
  have ha₂ : a n x u ≤ a n x P := by unfold a; gcongr
  have hd₁ : d n x q ≤ d n x v := by unfold d; gcongr
  have hd₂ : d n x v ≤ d n x Q := by unfold d; gcongr
  have hb₁ : b n x q ≤ b n x v := by unfold b; gcongr
  have hb₂ : b n x v ≤ b n x Q := by unfold b; gcongr
  have hA := ha.trans_le ha₁
  have hD := hd.trans_le hd₁
  have hB := hb.trans_le hb₁
  have hA' := hA.trans_le ha₂
  have hB' := hB.trans_le hb₂
  have hD' := hD.trans_le hd₂
  have hP := (hp.trans_le hu).trans_le hu'
  have hj : n-x*d n x v ≤ n-x*d n x q := by gcongr
  have hj' : n-x*d n x Q ≤ n-x*d n x v := by gcongr
  have hj₀ := h.positive
  have hj₁ := hj₀.trans hj'
  have hj₂ := hj₁.trans hj
  have ht : 0 ≤ n*(n-1)-a n x P*d n x Q := nonneg_of_mul_nonneg_right
    ((show 0 ≤ 2*(n-1)*(rad n x*P)*(n-x*d n x q) by positivity).trans h.curvature)
    (by positivity)
  refine ⟨le_trans ?_ (h.root.trans ?_),le_trans ?_ (h.beta.trans ?_),
    le_trans ?_ (h.slope.trans ?_),le_trans ?_ (h.cost.trans ?_),
    le_trans ?_ (h.curvature.trans ?_),hj₁,le_trans ?_ (h.upper.trans ?_)⟩ <;> gcongr

/-- Only the normalization price still depends on the proposed polynomial. -/
structure Bounds (R : Band) (n : ℕ) (K t : ℝ) : Prop where
  root : 0.938 ≤ tangentRoot n K t
  slope : SignedTangent.slope n t ≤ 0.16
  cost : K*SignedTangent.slope n t ≤ 1.1
  beta : ∀ c, tangentValue n c t ≤ 1 → tangentBeta n K c t ≤ (Box.ofBand R).maxBeta/1000
  signs : ∀ c, n*(1-tangentValue n c t) ≤ R.row.center → Nonempty (CenterSigns n K c t R)

private lemma recover (hr : R.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : H n t = K * L n t) {p q : ℝ} (ha : 0 < a n t p) (hb : 0 < b n t q)
    (hd : 0 < d n t q) (hm : angularM n t = n/a n t p) (hn : angularN n t = n/b n t q)
    (hk : K*d n t q = b n t q) (h : (Box.ofBand R).Signs n t p p q q) : Bounds R n K t := by
  have h₃ : 3 < (n:ℝ) := by linarith [hr.bounds.1]
  have hp : 0 < (n:ℝ) := by linarith
  have hm₀ : 0 < (n:ℝ)-1 := by linarith
  have hk₀ : 0 < K := by linarith [hr.bounds.2.1]
  have hkd : K = b n t q/d n t q := (eq_div_iff hd.ne').mpr hk
  have hM : centerM n t = ((n:ℝ)-1)/a n t p := by rw [centerM,hm]; field_simp
  have hQ : centerQ n t = rad n t*p/a n t p := by
    rw [centerQ,hm]; field_simp; unfold a; ring
  have hB : centerB n t = -(n*(n-1)-a n t p*d n t q)/(a n t p*b n t q) := by
    rw [centerB,hm,hn]; field_simp; unfold b; ring
  have hD : centerD n K t = ((n:ℝ)-1)*(n-t*d n t q)/(a n t p*d n t q) := by
    rw [centerD,hQ,hB,hkd]; field_simp; unfold a; ring
  obtain ⟨_,hq,hd',hl,hu,_⟩ := tangent_center_formulas h₃ hk₀ ht ht₀ he 1
  change 0 < centerQ n t at hq
  change 0 < centerD n K t at hd'
  change _ = -centerB n t / centerQ n t at hu
  rw [mul_assoc] at hl
  change _ = 1 / (√K * centerM n t) at hl
  have hsl : -centerB n t ≤ 0.16 * centerQ n t := by
    rw [hB,hQ]; field_simp; linarith only [h.slope]
  have hrt : 0.938^2*K*centerM n t^2 ≤ 1 := by
    rw [hM,hkd]; field_simp; linarith only [h.root]
  have hmp : 0 < centerM n t := hM.symm ▸ div_pos hm₀ ha
  have hs := sqrt_pos.mpr hk₀
  constructor
  · rw [hl,le_div_iff₀ (mul_pos hs hmp)]
    apply le_of_sq_le_sq _ zero_le_one
    rw [mul_pow,mul_pow,sq_sqrt hk₀.le,one_pow,← mul_assoc]
    exact hrt
  · rwa [hu,div_le_iff₀ hq]
  · rw [hu,← mul_div_assoc,div_le_iff₀ hq,hB,hQ,hkd]
    field_simp
    linarith only [h.cost]
  · intro c hc
    have hβ := (tangent_center_formulas h₃ hk₀ ht ht₀ he c).2.2.2.2.2
    rw [mul_assoc (tangentValue n c t)] at hβ
    change _ = tangentValue n c t * centerM n t / (√K * centerD n K t) at hβ
    rw [hβ,div_le_iff₀ (mul_pos hs hd')]
    refine (mul_le_mul_of_nonneg_right hc hmp.le).trans ?_
    have hu : 0 ≤ ((Box.ofBand R).maxBeta:ℝ)/1000 := by
      cases R <;> norm_num [Box.ofBand,Box.maxBeta]
    apply le_of_sq_le_sq _ (mul_nonneg hu (mul_pos hs hd').le)
    rw [one_mul,mul_pow,mul_pow,sq_sqrt hk₀.le,hM,hD,hkd]
    field_simp
    linarith only [h.upper]
  intro c hc
  obtain ⟨_,_,hg,hg'⟩ := domain hr
  refine ⟨⟨_,hg,hg'.trans ?_,?_,?_,?_,?_,hc⟩⟩
  · rw [sub_le_comm,le_div_iff₀ hp]
    linarith only [hc]
  · linarith only [hrt,mul_nonneg hk₀.le (sq_nonneg (centerM n t))]
  · rw [hM,hD,hkd]; field_simp; linarith only [h.beta]
  · linarith only [hsl,hq]
  rw [hB,hQ,hD,hkd]; field_simp; linarith only [h.curvature]

/-- Kernel-checked center estimates for all six angular rectangles. -/
theorem bounds (hr : R.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t) (he : H n t = K * L n t) :
    Bounds R n K t := by
  let y := (n:ℝ)/41-1
  obtain ⟨hy,_,hg,_⟩ := domain hr
  have hy₀ := Box.y_nonneg hy
  have hn : (n:ℝ) = 41*(1+y) := by unfold y; ring
  have hn₄ : 41 ≤ (n:ℝ) := by linarith [hr.bounds.1]
  have hn₃ : 3 < (n:ℝ) := by linarith
  have hn₀ : 0 < (n:ℝ) := by linarith
  have hn₁ : 0 < (n:ℝ)-1 := by linarith
  have hrad := rad_pos hn₀ ht
  have hp : 0 < lowP.atX y t := div_pos (lowP.num.pos (by decide) ht₀.le hy₀)
    (lowP.den.pos (by decide) ht₀.le hy₀)
  have hq : 0 < lowQ.atX y t := div_pos (lowQ.num.pos (by decide) ht₀.le hy₀)
    (lowQ.den.pos (by decide) ht₀.le hy₀)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Axis.Certificate.bracket hn₄ ht ht₀.le hy₀ hn
  have hu := hp.trans_le h₁
  have hv := hq.trans_le h₃
  have ha : 0 < a n t (logRate n (n-1) t) := by unfold a; positivity
  have hd : 0 < d n t (logRate n n t) := by unfold d; positivity
  obtain ⟨hb,hb'⟩ := Roots.flux_L hn₃ ht
  rw [he] at hb'
  have hk : K*d n t (logRate n n t) = b n t (logRate n n t) := by
    apply mul_right_cancel₀ (L_pos hn₃ ht).ne'
    linarith only [hb']
  obtain ⟨hm,hN⟩ := Roots.kernel_eq hn₃ ht
  exact recover hr ht ht₀ he ha hb hd hm hN hk
    (mono hn₄ ht₀.le hrad hp hq hg h₁ h₂ h₃ h₄ (Box.certified hy hn (bracket hr ht he)))

/-- For the initial band the affine support has slope five. For all later
bands the parameter-dependent slope may be any nonnegative number up to `1.7K`. -/
def maxSlope (R : Band) (K : ℝ) : ℝ :=
  match R with
  | .initial | .calibration => 5
  | _ => 1.7*K

lemma Bounds.slope_cost (h : Bounds R n K t) (hr : R.Covers n K) (ht : t ∈ band n)
    {m : ℝ} (hm : m ≤ maxSlope R K) : m * SignedTangent.slope n t ≤ R.row.slopeCost := by
  refine (mul_le_mul_of_nonneg_right hm (slope_nonneg (by linarith [hr.bounds.1]) ht)).trans ?_
  cases R <;> norm_num [maxSlope,Band.row] <;> linarith only [h.cost,h.slope]

end SphericalCovering.AngularLoss.AngularRoot
