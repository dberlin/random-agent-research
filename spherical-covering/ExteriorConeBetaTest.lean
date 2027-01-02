module

public import ExteriorConeBeta
import all ExteriorRootTable

@[expose] public section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set Axis Axis.Certificate Roots Roots.Table
open SignedTangent (band rad_pos)
open SphericalCovering.AxisPolynomial SphericalCovering.AxisPolynomial.P

private def highCut : Strip → ℤ
  | .first => 85
  | .second => 75
  | .third => 78

private def betaTest (s : Strip) : P :=
  let k := strip (row s)
  sq (c (highCut s))*k.B lowQ*sq (k.J highQ)*k.hom highQ.den -
    sq (c 101)*sq (k.D highQ)*k.D highQ*k.hom lowQ.den*sq k.V

set_option maxHeartbeats 5000000 in
private theorem verified (s : Strip) : (betaTest s).ok ∧ ((strip (row s)).J highQ).ok := by
  cases s <;> constructor <;> decide +kernel

noncomputable section
variable {s : Strip} {n : ℕ} {t K y u v c₀ : ℝ}

set_option maxHeartbeats 850000 in
private lemma upper_window (s : Strip) (h : Window (strip (row s)) n t u v y) :
    let q := lowQ.atX y t
    let Q := highQ.atX y t
    0 ≤ (n:ℝ)-t*d n t Q ∧
      (1.01:ℝ)^2*d n t Q^3 ≤ (rightRow s).betaMax^2*b n t q*((n:ℝ)-t*d n t Q)^2 := by
  have lq : 0 < lowQ.den.a.1 := by decide
  have uq : 0 < highQ.den.a.1 := by decide
  have hF := h.pos _ lq
  have hG := h.pos _ uq
  have hv := h.hv
  have hb := P.nonneg _ (verified s).1 h.hu h.hy
  have hj := P.nonneg _ (verified s).2 h.hu h.hy
  rw [h.J highQ uq] at hj
  have he : (highCut s:ℝ) = 100*(rightRow s).betaMax := by cases s <;> norm_num [highCut,rightRow]
  simp only [betaTest,Table.sq,eval_sub,eval_mul,eval_c,Int.cast_ofNat,h.V,h.B lowQ lq,h.J highQ uq,
    h.D highQ uq,he] at hb
  refine ⟨nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left hj hG) (pow_pos hv 3),?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < 10000*v^8*((strip (row s)).hom lowQ.den).eval u y*
    ((strip (row s)).hom highQ.den).eval u y^3 by positivity)
  linarith only [hb]

theorem beta_bound (hs : s.Covers n K) (ht : t ∈ band n) (ht₀ : 0 < t)
    (he : SignedTangent.H n t = K*SignedTangent.L n t) (hf : tangentValue n c₀ t ≤ 1.01) :
    tangentBeta n K c₀ t ≤ (rightRow s).betaMax := by
  let y := (n:ℝ)/41-1
  have hy : 0 ≤ y := by unfold y; linarith [hs.1]
  have hn : (n:ℝ) = 41*(1+y) := by unfold y; ring
  obtain ⟨u,v,h⟩ := Table.window s hy hn (Roots.bracket hs ht he)
  obtain ⟨hu,hb⟩ := upper_window s h
  obtain ⟨_,_,hl,hr⟩ := Axis.Certificate.bracket hs.1 ht ht₀.le hy hn
  have hrad := rad_pos (by linarith [hs.1] : 0 < (n:ℝ)) ht
  have hq : 0 < lowQ.atX y t := div_pos (lowQ.num.pos (by decide) ht₀.le hy)
    (lowQ.den.pos (by decide) ht₀.le hy)
  have hd : 0 < d n t (lowQ.atX y t) := by unfold d; positivity
  have hd₁ : d n t (lowQ.atX y t) ≤ d n t (logRate n n t) := by unfold d; gcongr
  have hd₂ : d n t (logRate n n t) ≤ d n t (highQ.atX y t) := by unfold d; gcongr
  have hn' : 0 ≤ (n:ℝ)-1 := by linarith [hs.1]
  have hbl : 0 ≤ b n t (lowQ.atX y t) := by unfold b; positivity
  have hbu : b n t (lowQ.atX y t) ≤ b n t (logRate n n t) := add_le_add_right hd₁ _
  refine beta_upper hs ht ht₀ he hf ?_
  refine le_trans ?_ (hb.trans ?_)
  · have := hd.trans_le hd₁
    gcongr
  · gcongr
    exact mul_nonneg (sq_nonneg _) (hbl.trans hbu)

end
end SphericalCovering.AngularLoss.Exterior.C16.Cone
