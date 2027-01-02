module

public import FrameProbability
public import SignedTangent

@[expose] public section

/-! # Spherical cutoff rows for the signed frame budget

The disintegration supplies two unnormalized first moments and an identity
for the relative completion probability. No tangent, order, or loss bounds
are required of the rows. Only values on the open chamber enter the proof. -/

noncomputable section
namespace SphericalCovering.SignedExit
open Module MeasureTheory FrameProbability FrameBudget SignedTangent

lemma relative_order {N t x : ℝ} (hn : 3 < N) (ht : t ∈ band N) (hx : x ∈ band N) :
    (0 ≤ L N x/L N t-1 ∧ e N t x ≤ 0 ∧ H N x/H N t-1 ≤ 0) ∨
    (L N x/L N t-1 ≤ 0 ∧ 0 ≤ e N t x ∧ 0 ≤ H N x/H N t-1) := by
  have hq := q_pos (by linarith : 0 < N) (by linarith : 2 < N-1) hx
  unfold e
  rcases le_total x t with h|h
  · obtain ⟨hq',hh,hl⟩ := SignedTangent.order hn hx ht h
    exact .inl ⟨sub_nonneg.mpr ((one_le_div (L_pos hn ht)).mpr hl),
      sub_nonpos.mpr ((div_le_one hq).mpr hq'),sub_nonpos.mpr ((div_le_one (H_pos hn ht)).mpr hh)⟩
  obtain ⟨hq',hh,hl⟩ := SignedTangent.order hn ht hx h
  exact .inr ⟨sub_nonpos.mpr ((div_le_one (L_pos hn ht)).mpr hl),
    sub_nonneg.mpr ((one_le_div hq).mpr hq'),sub_nonneg.mpr ((one_le_div (H_pos hn ht)).mpr hh)⟩

lemma relative_price {N t : ℝ} (hn : 3 < N) (ht : t ∈ band N) (x : ℝ) :
    b N t x = e N t x + (C N t*H N t*L N t)*((L N x/L N t-1)-(H N x/H N t-1)) := by
  have hh := H_pos hn ht
  have hl := L_pos hn ht
  unfold b
  field_simp
  ring

variable {E I : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {μ : Measure E} {n : ℕ} {B : I → Basis (Fin n) ℝ E}
    {F : I → Chamber (Fin n) E} {q₀ t β : ℝ}

lemma normalized_moment {f : I → Fin n → E → ℝ} {m : I → Fin n → ℝ}
    (hpos : ∀ c, 0 < weights μ B c) (hi : RowIntegrable μ B f)
    (h : ∀ c i, rawRow μ B f c i = weights μ B c * m c i) (a : ℝ) :
    let g := fun c i w => f c i w/a-1
    RowIntegrable μ B g ∧ ∀ c i, rawRow μ B g c i = weights μ B c*(m c i/a-1) := by
  have hc (c : I) (a : ℝ) : IntegrableOn (fun _ => a) (basisInterior (B c)) μ :=
    integrableOn_const (ENNReal.toReal_pos_iff.mp (hpos c)).2.ne
  constructor
  · intro c i
    exact ((show Integrable (f c i) (μ.restrict (basisInterior (B c))) from hi c i).div_const a).sub
      (hc c 1)
  intro c i
  have h1 := h c i
  have hf := hi c i
  unfold IntegrableOn at hf
  unfold rawRow at h1 ⊢
  rw [integral_sub (hf.div_const a) (hc c 1),integral_div,h1,setIntegral_const,smul_eq_mul]
  unfold weights
  ring

variable [BorelSpace E]

/-- Construct the signed exit observables directly from the cutoff function.
`hH` and `hL` are conditional mean identities with the chamber mass cleared.
The product condition is on the chamber averages, not pointwise cutoffs. -/
def exitMoments (hn : 3 < (n : ℝ)) (ht : t ∈ band n) (ht0 : 0 ≤ t)
    (x q : I → Fin n → E → ℝ) (l : I → Fin n → ℝ)
    (hx : ∀ c i, ∀ w ∈ basisInterior (B c), x c i w ∈ band n)
    (hq : ∀ c i, ∀ w ∈ basisInterior (B c), discrepancy q₀ q c i w = e n t (x c i w))
    (hpos : ∀ c, 0 < weights μ B c)
    (hiE : RowIntegrable μ B (discrepancy q₀ q))
    (hiH : RowIntegrable μ B (fun c i w => H n (x c i w)))
    (hiL : RowIntegrable μ B (fun c i w => L n (x c i w)))
    (hH : ∀ c i, rawRow μ B (fun c i w => H n (x c i w)) c i =
      weights μ B c * axialMean (F c) (l c) i)
    (hL : ∀ c i, rawRow μ B (fun c i w => L n (x c i w)) c i = weights μ B c * l c i)
    (hnorm : ∀ c, ‖centroid (F c) (l c)‖^2 ≤ n)
    (hprod : ∀ c i, axialMean (F c) (l c) i * l c i ≤ (2-1/β)*H n t*L n t) :
    ExitMoments μ B F q₀ (H n t) (L n t) (C n t) β := by
  have hu := normalized_moment hpos hiL hL (L n t)
  have hv := normalized_moment (m := fun c i => axialMean (F c) (l c) i) hpos hiH hH (H n t)
  have hs (c : I) := (open_basisInterior (B c)).measurableSet
  have hc (c : I) (a : ℝ) : IntegrableOn (fun _ => a) (basisInterior (B c)) μ :=
    integrableOn_const (ENNReal.toReal_pos_iff.mp (hpos c)).2.ne
  refine {
    q := q
    b := fun c i w => b n t (x c i w)
    u := fun c i w => L n (x c i w)/L n t-1
    v := fun c i w => H n (x c i w)/H n t-1
    l := l
    slope := slope n t
    slope_nonneg := slope_nonneg hn ht
    positive := hpos
    intE := hiE
    intB := ?_
    intU := hu.1
    intV := hv.1
    lpos := ?_
    norm := hnorm
    momentU := hu.2
    momentV := hv.2
    lower := ?_
    order := ?_
    price := ?_
    loss := ?_
    product := hprod
    tangentL := ?_
    tangentE := ?_ }
  · intro c i
    have hu' := hu.1 c i
    have hv' := hv.1 c i
    unfold IntegrableOn at hu' hv'
    refine ((hiE c i).add ((hu'.sub hv').const_mul (C n t*H n t*L n t))).congr_fun ?_ (hs c)
    intro w hw
    simp only [Pi.add_apply,Pi.sub_apply,hq c i w hw]
    exact (relative_price hn ht (x c i w)).symm
  · intro c i
    apply nonneg_of_mul_nonneg_right _ (hpos c)
    rw [← hL c i]
    exact setIntegral_nonneg (hs c) fun w hw => (L_pos hn (hx c i w hw)).le
  · intro c i w hw
    linarith only [div_nonneg (L_pos hn (hx c i w hw)).le (L_pos hn ht).le]
  · intro c i w hw
    rw [hq c i w hw]
    exact relative_order hn ht (hx c i w hw)
  · intro c i w hw
    rw [hq c i w hw]
    exact relative_price hn ht _
  · intro c i w hw
    rw [hq c i w hw]
    exact loss hn ht ht0 (hx c i w hw)
  · intro c i
    have hi := hiH c i
    have hj := hiL c i
    have hh := hH c i
    have hl := hL c i
    unfold IntegrableOn at hi hj
    unfold rawRow at hh hl
    have he : 0 ≤ ∫ w in basisInterior (B c),
        L n (x c i w)-L n t + slope n t*(H n (x c i w)-H n t) ∂μ :=
      setIntegral_nonneg (hs c) fun w hw => tangentL hn ht (hx c i w hw)
    have il : Integrable (fun w => L n (x c i w)-L n t) (μ.restrict (basisInterior (B c))) :=
      hj.sub (hc c (L n t))
    have ih : Integrable (fun w => H n (x c i w)-H n t) (μ.restrict (basisInterior (B c))) :=
      hi.sub (hc c (H n t))
    rw [integral_add il (ih.const_mul _),
      integral_const_mul,integral_sub hi (hc c (H n t)),integral_sub hj (hc c (L n t)),
      setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,hh,hl] at he
    apply nonneg_of_mul_nonneg_right _ (hpos c)
    unfold weights at he ⊢
    linarith only [he]
  intro c i
  have hi := hiH c i
  have hh := hH c i
  unfold IntegrableOn at hi
  unfold rawRow at hh ⊢
  have he : (∫ w in basisInterior (B c),
      C n t*(L n t+H n t*slope n t)*(H n (x c i w)-H n t) ∂μ) ≤
      ∫ w in basisInterior (B c), discrepancy q₀ q c i w ∂μ := by
    refine setIntegral_mono_on ((hi.sub (hc c (H n t))).const_mul _) (hiE c i) (hs c) ?_
    intro w hw
    rw [hq c i w hw]
    exact tangentE hn ht (hx c i w hw)
  rw [integral_const_mul,integral_sub hi (hc c (H n t)),setIntegral_const,smul_eq_mul,hh] at he
  unfold weights at he ⊢
  linarith only [he]

end SphericalCovering.SignedExit
