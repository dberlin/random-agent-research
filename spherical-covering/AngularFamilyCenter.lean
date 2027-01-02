module

public import AngularFamilyAssembly
import all AngularFamilyC
import all AngularRootCell
import all ExteriorRoots

/-! Eliminate K at the root by the two logarithmic-derivative barriers.
A single rational chart covers 1.91 ≤ t < 2.25. All sign certificates are
univariate integer polynomials: no rounding of the root, no K mesh. -/

namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
namespace Center
open Exterior Exterior.Axis Exterior.Axis.Certificate Exterior.Roots SignedTangent Real
open SphericalCovering.AxisPolynomial
open Set (Icc Ico)

private def p₀ := price[0]?.getD 0
private def p₁ := price[1]?.getD 0
private def p₂ := price[2]?.getD 0
private def p₃ := price[3]?.getD 0
private def p₄ := price[4]?.getD 0
private def tail := Edge.mass (price.drop 5)

private abbrev Row := List ℤ
local infixl:65 " +ₚ " => P.addRow
private def minus (a b : Row) := P.addRow a (P.negRow b)
local infixl:65 " -ₚ " => minus
local infixl:70 " *ₚ " => P.mulRow

private def power (p : Row) : ℕ → Row
  | 0 => [1]
  | n+1 => p *ₚ power p n

private def U : Row := [191,225]
private def V : Row := [100,100]
private def sq (p : Row) := p *ₚ p
private def W := [46] *ₚ sq V -ₚ sq U
private def coeff (v : ℕ × ℕ) : Row := [41*v.1+5*v.2]

/-- Homogenize at t=U/V, clearing the common factor 41 from y=5/41. -/
private def hom (f : Form) :=
  coeff f.a *ₚ power V 5 +ₚ U *ₚ (coeff f.b *ₚ power V 4 +ₚ U *ₚ
    (coeff f.c *ₚ power V 3 +ₚ U *ₚ (coeff f.d *ₚ sq V +ₚ U *ₚ
      (coeff f.e *ₚ V +ₚ U *ₚ coeff f.f))))

private def A (p : Pair) := [45] *ₚ U *ₚ V *ₚ hom p.den +ₚ W *ₚ hom p.num
private def D (q : Pair) := U *ₚ V *ₚ hom q.den +ₚ W *ₚ hom q.num
private def Z (q : Pair) := [90] *ₚ U *ₚ V *ₚ hom q.den -ₚ [11] *ₚ D q

private def numerator (q : Pair) (σ : ℤ) :=
  let r := D q
  let z := Z q
  [p₀+σ*tail] *ₚ power r 4 +ₚ z *ₚ ([p₁] *ₚ power r 3 +ₚ z *ₚ
    ([p₂] *ₚ sq r +ₚ z *ₚ ([p₃] *ₚ r +ₚ z *ₚ [p₄])))

private def left (p q : Pair) (σ : ℤ) :=
  sq ([46000] *ₚ A p *ₚ numerator q σ) *ₚ power ([46] *ₚ sq V) 45

private def right (p q : Pair) (c : ℤ) :=
  sq ([46*c] *ₚ sq V *ₚ hom p.den *ₚ [den] *ₚ power (D q) 4) *ₚ power W 45

private def ok (p : Row) := p.all fun z => decide (0 ≤ z)

set_option maxRecDepth 5000
set_option maxHeartbeats 4000000 in
private theorem lower : ok ([2] *ₚ D lowQ -ₚ Z lowQ) ∧ ok (numerator lowQ (-1)) ∧
    ok (left lowP lowQ (-1) -ₚ right lowP lowQ 45821) := by decide +kernel

set_option maxHeartbeats 4000000 in
private theorem upper : ok ([2] *ₚ D highQ +ₚ Z highQ) ∧
    ok (right highP highQ 46000 -ₚ left highP highQ 1) := by decide +kernel

noncomputable section
variable {K t x u v : ℝ}

private lemma valid {p : Row} (hp : ok p) (hu : 0 ≤ u) : 0 ≤ P.row u p :=
  Dense.positive (f := fun z : ℤ => (z:ℝ)) (ok := fun z => decide (0 ≤ z))
    (fun z hz => by exact_mod_cast (of_decide_eq_true hz : 0 ≤ z)) hu p hp

private lemma single (a : ℤ) : P.row u [a] = a := by simp [P.row,Dense.eval]

private lemma poly_power (p : Row) (n : ℕ) : P.row u (power p n) = P.row u p ^ n := by
  induction n with
  | zero => simp [power,single]
  | succ n ih => rw [power,P.row_mul,ih,pow_succ']

private lemma poly_sq (p : Row) : P.row u (sq p) = P.row u p ^ 2 := by rw [sq,P.row_mul,pow_two]

private def quartic (z : ℝ) : ℝ := p₀ + z*(p₁ + z*(p₂ + z*(p₃ + z*p₄)))

private lemma monotone {x y : ℝ} (hx : -2 ≤ x) (hy : y ≤ 2) (h : x ≤ y) :
    quartic y ≤ quartic x := by
  have hn : (p₁:ℝ)+p₂*4+p₄*32 ≤ 0 := by
    exact_mod_cast (by decide +kernel : p₁+p₂*4+p₄*32 ≤ 0)
  have h₂ : (0:ℝ) ≤ p₂ := by exact_mod_cast (by decide +kernel : 0 ≤ p₂)
  have h₃ : (p₃:ℝ) ≤ 0 := by exact_mod_cast (by decide +kernel : p₃ ≤ 0)
  have h₄ : (0:ℝ) ≤ p₄ := by exact_mod_cast (by decide +kernel : 0 ≤ p₄)
  have ha : x+y ≤ 4 := by linarith
  have hb : x^2+y^2 ≤ 8 := by nlinarith
  have hd : (p₁:ℝ)+p₂*(x+y)+p₃*(x^2+x*y+y^2)+p₄*((x+y)*(x^2+y^2)) ≤ 0 := by
    have hc : (x+y)*(x^2+y^2) ≤ 32 := (mul_le_mul ha hb (by positivity) (by norm_num)).trans (by norm_num)
    linarith only [hn,mul_le_mul_of_nonneg_left ha h₂,mul_le_mul_of_nonneg_left hc h₄,
      mul_nonpos_of_nonpos_of_nonneg h₃ (show 0 ≤ x^2+x*y+y^2 by nlinarith [sq_nonneg (x+y)])]
  unfold quartic
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h) hd]

private lemma price_interval (hk : K ∈ Icc (6:ℝ) 7) :
    |family.L K * den - quartic (2*K-13)| ≤ tail := by
  let z := 2*K-13
  have hd : (0:ℝ) < den := by norm_num [den]
  have he : family.L K * den = Edge.atZ z price := by
    change decode [price] K 0 * den = _
    have h : price.take 23 = price := by decide +kernel
    rw [← h,Edge.atZ_take]
    simp only [decode,IntegerMatrix.coeff₂,List.getElem?_cons_zero,Option.getD_some,Finset.sum_mul,h,z]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have ht : Edge.atZ z price - quartic z = z^5 * Edge.atZ z (price.drop 5) := by
    change Edge.atZ z (p₀::p₁::p₂::p₃::p₄::price.drop 5) - quartic z = _
    simp only [Edge.atZ,quartic]
    ring
  rw [he,ht,abs_mul,abs_pow]
  exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
    (abs_le.mpr (parameter hk)))).trans (Edge.atZ_bound (parameter hk) _)

private structure RootChart (t u v : ℝ) : Prop where
  hu : 0 ≤ u
  hv : 0 < v
  xu : P.row u U = t*v
  xv : P.row u V = v

private lemma chart (ht : t ∈ Ico (1.91:ℝ) 2.25) : ∃ u v, RootChart t u v := by
  let u := (100*t-191)/(225-100*t)
  have hd : 0 < 225-100*t := by linarith only [ht.2]
  have hu : 0 ≤ u := div_nonneg (by linarith only [ht.1]) hd.le
  refine ⟨u,100*(1+u),hu,by positivity,?_,?_⟩
  · norm_num [P.row,U,Dense.eval,u]
    field_simp
    ring
  norm_num [P.row,V,Dense.eval]
  ring

private def zAt (t : ℝ) (q : Pair) := 90*t / d 46 t (q.atX (5/41) t) - 11
private def rate (t : ℝ) (p : Pair) := a 46 t (p.atX (5/41) t)

namespace RootChart
variable (w : RootChart t u v)
include w

private lemma hw : P.row u W = rad 46 t*v^2 := by
  simp only [W,minus,P.row_add,P.row_neg,P.row_mul,poly_sq,single,w.xu,w.xv,rad,Int.cast_ofNat]
  ring

private lemma eh (f : Form) : P.row u (hom f) = 41*f.poly.eval t (5/41)*v^5 := by
  simp only [hom,coeff,Form.poly,line,P.row_add,P.row_mul,poly_sq,poly_power,single,w.xu,w.xv,
    P.eval_add,P.eval_mul,P.eval_X,P.eval_Y,P.eval_c,Int.cast_add,Int.cast_mul,Int.cast_natCast,
    Int.cast_ofNat]
  ring

private lemma pos (ht : 0 ≤ t) (p : Pair) (hp : 0 < p.den.a.1) : 0 < P.row u (hom p.den) := by
  rw [w.eh]
  exact mul_pos (mul_pos (by norm_num) (p.den.pos hp ht (by norm_num))) (pow_pos w.hv _)

private lemma quotient (ht : 0 ≤ t) (p : Pair) (hp : 0 < p.den.a.1) :
    P.row u (hom p.num) = p.atX (5/41) t * P.row u (hom p.den) := by
  rw [w.eh,w.eh,Pair.atX]
  have h := p.den.pos hp ht (by norm_num : (0:ℝ) ≤ 5/41)
  field_simp

private lemma ea (ht : 0 ≤ t) (p : Pair) (hp : 0 < p.den.a.1) :
    P.row u (A p) = rate t p * v^2 * P.row u (hom p.den) := by
  simp only [A,P.row_add,P.row_mul,single,Int.cast_ofNat,w.xu,w.xv,w.hw,w.quotient ht p hp,rate,a]
  ring

private lemma ed (ht : 0 ≤ t) (q : Pair) (hq : 0 < q.den.a.1) :
    P.row u (D q) = d 46 t (q.atX (5/41) t) * v^2 * P.row u (hom q.den) := by
  simp only [D,P.row_add,P.row_mul,w.xu,w.xv,w.hw,w.quotient ht q hq,d]
  ring

private lemma ez (ht : 0 ≤ t) (q : Pair) (hq : 0 < q.den.a.1) (hd : 0 < d 46 t (q.atX (5/41) t)) :
    P.row u (Z q) = zAt t q * P.row u (D q) := by
  simp only [Z,minus,P.row_add,P.row_mul,P.row_neg,w.xu,w.xv,single,Int.cast_ofNat,w.ed ht q hq,zAt]
  field_simp
  ring

private lemma en (ht : 0 ≤ t) (q : Pair) (hq : 0 < q.den.a.1) (hd : 0 < d 46 t (q.atX (5/41) t))
    (σ : ℤ) : P.row u (numerator q σ) = (quartic (zAt t q) + σ*tail) * P.row u (D q)^4 := by
  simp only [numerator,P.row_add,P.row_mul,single,poly_sq,poly_power,Int.cast_add,Int.cast_mul,
    w.ez ht q hq hd,quartic]
  ring

private def common (p q : Pair) (u v : ℝ) :=
  (v^2 * P.row u (hom p.den) * P.row u (D q)^4)^2 * (46*v^2)^45

private lemma common_pos (ht : 0 ≤ t) (p q : Pair) (hp : 0 < p.den.a.1)
    (hd : 0 < P.row u (D q)) : 0 < common p q u v := by
  have hv := w.hv
  have h₁ := w.pos ht p hp
  unfold common
  positivity

private lemma el (ht : 0 ≤ t) (p q : Pair) (hp : 0 < p.den.a.1)
    (hq : 0 < q.den.a.1) (hd : 0 < d 46 t (q.atX (5/41) t)) (σ : ℤ) :
    P.row u (left p q σ) = (46000*rate t p*(quartic (zAt t q)+σ*tail))^2 * common p q u v := by
  simp only [left,poly_sq,poly_power,P.row_mul,single,Int.cast_ofNat,w.ea ht p hp,
    w.en ht q hq hd σ,w.xv,common]
  ring

private lemma er (p q : Pair) (c : ℤ) :
    P.row u (right p q c) = (46*(c:ℝ)*den)^2 * (1-t^2/46)^45 * common p q u v := by
  have h : P.row u W = (1-t^2/46)*(46*v^2) := by rw [w.hw,rad]; ring
  simp only [right,poly_sq,poly_power,P.row_mul,single,Int.cast_mul,Int.cast_ofNat,
    w.xv,h,common,mul_pow]
  generalize (1-t^2/46)^45 = r
  ring

private lemma numeric (ht : 0 ≤ t)
    (hd : 0 < d 46 t (lowQ.atX (5/41) t)) (hd' : 0 < d 46 t (highQ.atX (5/41) t)) :
    zAt t lowQ ≤ 2 ∧ -2 ≤ zAt t highQ ∧ 0 ≤ quartic (zAt t lowQ) - tail ∧
    (46*45821*(den:ℝ))^2 * (1-t^2/46)^45 ≤
      (46000*rate t lowP*(quartic (zAt t lowQ)-tail))^2 ∧
    (46000*rate t highP*(quartic (zAt t highQ)+tail))^2 ≤
      (46*46000*(den:ℝ))^2 * (1-t^2/46)^45 := by
  have hl : 0 < P.row u (D lowQ) := by
    rw [w.ed ht lowQ (by decide)]
    exact mul_pos (mul_pos hd (pow_pos w.hv _)) (w.pos ht lowQ (by decide))
  have hr : 0 < P.row u (D highQ) := by
    rw [w.ed ht highQ (by decide)]
    exact mul_pos (mul_pos hd' (pow_pos w.hv _)) (w.pos ht highQ (by decide))
  have h₁ := valid lower.1 w.hu
  have h₂ := valid upper.1 w.hu
  have h₃ := valid lower.2.1 w.hu
  have h₄ := valid lower.2.2 w.hu
  have h₅ := valid upper.2 w.hu
  simp only [minus,P.row_add,P.row_neg,P.row_mul,single,Int.cast_ofNat,
    w.ez ht lowQ (by decide) hd,w.ez ht highQ (by decide) hd'] at h₁ h₂
  simp only [minus,P.row_add,P.row_neg,w.en ht lowQ (by decide) hd,
    w.el ht lowP lowQ (by decide) (by decide) hd,
    w.el ht highP highQ (by decide) (by decide) hd',w.er,Int.cast_neg,Int.cast_one,
    Int.cast_ofNat,neg_one_mul,one_mul,← sub_eq_add_neg] at h₃ h₄ h₅
  exact ⟨le_of_mul_le_mul_right (by linarith only [h₁]) hl,
    le_of_mul_le_mul_right (by linarith only [h₂]) hr,
    nonneg_of_mul_nonneg_left h₃ (pow_pos hl _),
    le_of_mul_le_mul_right (sub_nonneg.mp h₄) (w.common_pos ht lowP lowQ (by decide) hl),
    le_of_mul_le_mul_right (sub_nonneg.mp h₅) (w.common_pos ht highP highQ (by decide) hr)⟩

end RootChart

private lemma true_rates (ht : t ∈ band 46) (ht₀ : 0 < t)
    (he : SignedTangent.H 46 t = K*SignedTangent.L 46 t) :
    0 < d 46 t (lowQ.atX (5/41) t) ∧ 0 < d 46 t (highQ.atX (5/41) t) ∧
    zAt t highQ ≤ 2*K-13 ∧ 2*K-13 ≤ zAt t lowQ ∧
    0 < rate t lowP ∧ rate t lowP ≤ a 46 t (logRate 46 45 t) ∧
    a 46 t (logRate 46 45 t) ≤ rate t highP ∧
    angularM 46 t = 46 / a 46 t (logRate 46 45 t) := by
  have hr := rad_pos (by norm_num : (0:ℝ) < 46) ht
  have hy : (0:ℝ) ≤ 5/41 := by norm_num
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Exterior.Axis.Certificate.bracket
    (by norm_num : (41:ℝ) ≤ 46) ht ht₀.le hy (by norm_num)
  norm_num only [show (46:ℝ)-1 = 45 by norm_num] at h₁ h₂
  have hq : 0 < lowQ.atX (5/41) t :=
    div_pos (lowQ.num.pos (by decide) ht₀.le hy) (lowQ.den.pos (by decide) ht₀.le hy)
  have hp : 0 < lowP.atX (5/41) t :=
    div_pos (lowP.num.pos (by decide) ht₀.le hy) (lowP.den.pos (by decide) ht₀.le hy)
  have hd : 0 < d 46 t (lowQ.atX (5/41) t) := by unfold d; positivity
  have hdl : d 46 t (lowQ.atX (5/41) t) ≤ d 46 t (logRate 46 46 t) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h₃ hr.le)
  have hdr : d 46 t (logRate 46 46 t) ≤ d 46 t (highQ.atX (5/41) t) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left h₄ hr.le)
  have hD := hd.trans_le hdl
  have hf := (Roots.flux_L (n := 46) (by norm_num) ht).2
  norm_num only [Nat.cast_ofNat,Roots.b,show (46:ℝ)-1 = 45 by norm_num] at hf
  rw [he] at hf
  have hK : K*d 46 t (logRate 46 46 t) = 45*t+d 46 t (logRate 46 46 t) := by
    apply mul_right_cancel₀ (SignedTangent.L_pos (by norm_num) ht).ne'
    linarith only [hf]
  have hz : 90*t/d 46 t (logRate 46 46 t) - 11 = 2*K-13 := by
    rw [sub_eq_iff_eq_add,div_eq_iff hD.ne']
    linarith only [hK]
  refine ⟨hd,hD.trans_le hdr,?_,?_,?_,?_,?_,?_⟩
  · rw [← hz,zAt]
    exact sub_le_sub (div_le_div_of_nonneg_left (by positivity) hD hdr) le_rfl
  · rw [← hz,zAt]
    exact sub_le_sub (div_le_div_of_nonneg_left (by positivity) hd hdl) le_rfl
  · unfold rate a; norm_num; positivity
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₁ hr.le)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h₂ hr.le)
  simpa only [Nat.cast_ofNat,show (46:ℝ)-1 = 45 by norm_num] using
    (Roots.kernel_eq (n := 46) (by norm_num) ht).1

end
end Center

open Center Exterior.Roots Exterior.Axis Exterior.Axis.Certificate SignedTangent Real
open Set (Icc Ico)

/-- The two center tests hold at the actual root, throughout the closed
initial K band, using only its defining equation and the checked price row. -/
public theorem centerPrice {K t : ℝ} (hk : K ∈ Icc (6:ℝ) 7) (ht : t ∈ band 46) (ht₀ : 0 < t)
    (he : SignedTangent.H 46 t = K*SignedTangent.L 46 t) : CenterPrice K t := by
  have hb : t ∈ Ico (1.91:ℝ) 2.25 := by
    have h := AngularRoot.bracket (covers hk) ht he
    norm_num [Box.ofBand,Box.right] at h ⊢
    exact h
  obtain ⟨u,v,w⟩ := chart hb
  obtain ⟨hd,hd',hz₁,hz₂,hr,hr₁,hr₂,hm⟩ := true_rates ht ht₀ he
  obtain ⟨hz₃,hz₄,hl,ha,hb'⟩ := w.numeric ht₀.le hd hd'
  have hp := abs_le.mp (price_interval hk)
  have h₁ := monotone (hz₄.trans hz₁) hz₃ hz₂
  have h₂ := monotone hz₄ (hz₂.trans hz₃) hz₁
  have hl' : quartic (zAt t lowQ) - tail ≤ family.L K*den := by linarith only [hp.1,h₁]
  have hu' : family.L K*den ≤ quartic (zAt t highQ) + tail := by linarith only [hp.2,h₂]
  have hg₀ : 0 < 1-t^2/46 := sub_pos.mpr ((div_lt_one (by norm_num)).mpr
    (sub_pos.mp (rad_pos (by norm_num) ht)))
  have hg : 0 ≤ angularG₀ 46 t := by
    unfold angularG₀
    exact Real.rpow_nonneg hg₀.le _
  have hg' : (1-t^2/46)^45 * angularG₀ 46 t ^ 2 = 1 := by
    rw [radial_sq _ ht,mul_inv_cancel₀ (by positivity)]
  have hc := hr.trans_le hr₁
  have hn : (0:ℝ) < den := by norm_num [den]
  have hv := hl.trans hl'
  have hlow : 46*45821*(den:ℝ) ≤ 46000*a 46 t (logRate 46 45 t)*(family.L K*den)*angularG₀ 46 t := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hr₁ (by norm_num : (0:ℝ) ≤ 46000)) hl' hl (by positivity)) hg)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow _ (angularG₀ 46 t)]
    have h := mul_le_mul_of_nonneg_right ha (sq_nonneg (angularG₀ 46 t))
    rwa [mul_assoc _ ((1-t^2/46)^45),hg',mul_one] at h
  have hupp : 46000*a 46 t (logRate 46 45 t)*(family.L K*den)*angularG₀ 46 t ≤ 46*46000*(den:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (mul_le_mul_of_nonneg_left hr₂ (by norm_num : (0:ℝ) ≤ 46000)) hu' hv
      (mul_nonneg (by norm_num) (hc.le.trans hr₂))) hg).trans ?_
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow _ (angularG₀ 46 t)]
    have h := mul_le_mul_of_nonneg_right hb' (sq_nonneg (angularG₀ 46 t))
    rwa [mul_assoc _ ((1-t^2/46)^45),hg',mul_one] at h
  rw [CenterPrice,Set.mem_Icc,hm,← mul_div_assoc,div_le_iff₀ hc,le_div_iff₀ hc]
  norm_num [Band.row]
  constructor
  · apply le_of_mul_le_mul_right _ hn
    linarith only [hlow]
  apply le_of_mul_le_mul_right _ hn
  linarith only [hupp]

/-- The two residual tasks for this band: diagonal bounds and the middle interval. -/
public theorem inputs_of_middle {K : ℝ} (hk : K ∈ Icc (6:ℝ) 7)
    (hb : (family.data 46 K).Budgets 46 K) (hm : MiddleControls K) :
    AngularInputs 46 K .initial :=
  inputs hk hb (hm.middle hk hb) fun _ ht ht₀ he => centerPrice hk ht ht₀ he

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
