module

public import SignedAverages
public import SignedRegularShape
public import SignedUniformNormal
public import LocalWitness

@[expose] public section

namespace SphericalCovering

open Module Real MeasureTheory ProbabilityTheory FrameBudget FrameProbability SignedScore
open SignedTangent (H L C)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {m n l : ℕ} {r : ℝ}

namespace SignedRegularShape
open SignedRegularMoments

/-- Numeric inputs for the regular-price comparison. All shape and
Taylor inequalities are consequences of the analytic bounds above. -/
def Scores (p : ℕ) (K δ : ℝ) : Prop :=
  ∃ k S B C : ℝ, 0 < k ∧ k ≤ K ∧ 0 ≤ 1+δ ∧ Nonempty (Certificate p K (sq S) B) ∧
    ((Nonempty (Certificate p K (leftCube S) C) ∧ 1+lossA B C ≤ (1+δ)*(1-sigma k*B)) ∨
      ∃ Q b : ℝ, Nonempty (Certificate p K (weightedSquare S (Astar p K S) Q) C) ∧
        S ∈ Set.Icc (1:ℝ) 2 ∧ 0 < Q ∧ remainder p K S ≤ Jstar p K S*Q ∧ 0 ≤ C ∧
        0 < b ∧ b ≤ exp (-(1/2))*speed p K 2^2/2 ∧
        1+lossB (Jstar p K S*C) b ≤ (1+δ)*(1-sigma k*B))

theorem Scores.price_bound {K t δ q₀ : ℝ}
    (h : Scores (n-1) K δ) (hn : 3 < n) (hk : 1 < K) (hu : K < n)
    (ht : t ∈ SignedTangent.band n) (ht₀ : 0 < t)
    (he : H n t = K * L n t) (hq : q₀ = SignedPerpLaw.tail n (t / √(n:ℝ))) :
    q₀ * regularPrice n K / n - 1 ≤ δ := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have hs : SignedRegularCone.Range p K := ⟨by exact_mod_cast hn,hk,hu⟩
  apply Test.regular hs ht ht₀ he hq
  obtain ⟨k,S,B,C,hk₀,hk',hd,⟨h₂⟩,hA | hB⟩ := h
  · obtain ⟨⟨h₃⟩,check⟩ := hA
    exact testA hs hk₀ hk' h₂ h₃ hd check
  · obtain ⟨Q,b,⟨h₃⟩,hS,hQ,hr,hC,hb,hb',check⟩ := hB
    exact testB_of_scores hs hk₀ hk' h₂ h₃ hS hQ hr hC hb hb' hd check

end SignedRegularShape

section Test
variable [MeasurableSpace E] [BorelSpace E] [NeZero n] [FiniteDimensional ℝ E]

open SignedAverages (frameScore frameExcess)

/-- One scalar certificate per dimension and cap radius, independent of
the covering, its cardinality, the fan, and the ambient realization. -/
structure FrameTest (n : ℕ) (r : ℝ) where
  p : Envelope
  t : ℝ
  q₀ : ℝ
  A₀ : ℝ
  h : ℝ
  a : ℝ
  b : ℝ
  β : ℝ
  P : ℝ
  δ₀ : ℝ
  R : ℝ
  m₀ : ℝ
  k₀ : ℝ
  hk : 1 < k₀
  hk' : k₀ * ((1-cos r^2)/(1-(n:ℝ)⁻¹)) ≤ capParameter n r
  ht : 0 ≤ t
  band : t ∈ SignedTangent.band n
  hq : 0 < q₀
  regular : SignedRegularShape.Scores (n-1) (capParameter n r) δ₀
  cap : q₀ = SignedPerpLaw.tail n (t / √(n:ℝ))
  hβ : 1 ≤ β
  product : (n:ℝ)/(n-1) ≤ (2-1/β)*H n t*L n t
  hroot : H n t = capParameter n r * L n t
  hh : 0 < h
  hr : h ≤ capParameter n r*L n t^2
  hA₀ : 0 < A₀
  hl : A₀ ≤ C n t*H n t*L n t
  ha : 1/(((1-cos r^2)/(1-(n:ℝ)⁻¹))*C n t*H n t*L n t) ≤ a
  hb : cos r^2/(((1-cos r^2)/(1-(n:ℝ)⁻¹))*C n t*H n t*L n t) ≤ b
  ha₀ : 0 ≤ a
  hb₀ : 0 ≤ b
  regime : let c := deviationCoefficient A₀ h
    (δ₀ * max (a+21*b) (1.05*c^2*β) ≤ p.x ∧ SignedScore.missed (β*δ₀) δ₀ ≤ m₀) ∨
    (β*δ₀ ≤ 0.0015 ∧ (a+(√b + c*√β)^2)*δ₀ ≤ p.x ∧ 0.72*√(β*δ₀) ≤ m₀)
  cost : 1/2 + R ≤ P
  frame : SignedFrame.Test n ((1-cos r^2)/(1-(n:ℝ)⁻¹)) (t / √(n:ℝ)) R P
  rho : 1 / (n : ℝ) ≤ p.r
  scores : SignedAverages.Test n t (capParameter n r) (β*δ₀) p
  positive : 0 < threshold R P δ₀ m₀ k₀ p.x
  gate : p.rhs (threshold R P δ₀ m₀ k₀ p.x) < (threshold R P δ₀ m₀ k₀ p.x)^2

theorem FrameTest.strict {v : Fin m → E} {B : Fin l → Basis (Fin n) ℝ E}
    {F : Fin l → Chamber (Fin n) E} (h : FrameTest n r) (hdim : finrank ℝ E = n)
    (hs : SupportedFan v B) (hc : UnitCapCover v r) (hinj : Function.Injective v)
    (hv : ∀ i, (F i).v = B i) (hd : ∀ i, (F i).d = (1-cos r^2)/(1-(n:ℝ)⁻¹))
    [Nonempty (Fin m)] (hk : ∀ i, (F i).k = cos r ^ 2) (hn : 6 < n)
    (hr : r ∈ Set.Ioo 0 (π/2)) (hK : 1 < capParameter n r) :
    regularPrice n (capParameter n r) < (m : ℝ) := by
  have hac : stdGaussian E ≪ (volume : Measure E) := by
    rw [Axial.gaussian_density]
    exact withDensity_absolutelyContinuous _ _
  have hn' : 3 < (n : ℝ) := by exact_mod_cast (show 3 < n by omega)
  let o := (stdOrthonormalBasis ℝ E).reindex (finCongr hdim)
  let u := o (0 : Fin n)
  have hu : ‖u‖ = 1 := o.orthonormal.1 _
  have hsig (c) : AngularLoss.Signed (SignedSurvival.matrix (B c)) 1 := by
    have hm := AngularLoss.chamber_signed (hs.signed hc ⟨hr.1.le, hr.2.le⟩ c)
      (show capParameter n r = n * cos r ^ 2 from rfl) 0 0
    intro x
    exact (mul_le_mul_of_nonneg_right hK.le (sq_nonneg _)).trans (hm x)
  have hcap : h.q₀ = (stdGaussian E).real (hit (h.t / √(n:ℝ)) u) := by
    rw [h.cap, ← SignedPerpLaw.zonal_tail_unit hdim hn' hu,
      SignedPair.zonal_tail hn' hdim u hu h.band,
      SignedCutoff.gaussian_hit hn' hdim hu h.band]
  let X := SignedExit.gaussianExitData hn' h.band h.ht hu h.hq hcap hv hsig h.product
  have hpos : 0 < √(n:ℝ) := Real.sqrt_pos_of_pos (by linarith)
  have ht : h.t/√(n:ℝ) ≤ 1 := (div_le_one hpos).mpr h.band.2.le
  have hk' (i) : 0 < (F i).k := by
    rw [hk]
    exact sq_pos_of_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩)
  have hroot (i) : H n h.t = n*(F i).k*L n h.t := by rw [hk]; exact h.hroot
  have hk₀ (i) : h.k₀ * (F i).d ≤ n * (F i).k := by rw [hd,hk]; exact h.hk'
  have hl₀ (i) : h.h ≤ n*(F i).k*L n h.t^2 := by rw [hk]; exact h.hr
  have ha (i) : 1/((F i).d*C n h.t*H n h.t*L n h.t) ≤ h.a := by rw [hd]; exact h.ha
  have hb (i) : (F i).k/((F i).d*C n h.t*H n h.t*L n h.t) ≤ h.b := by rw [hk,hd]; exact h.hb
  have hdpos : 0 < (1-cos r^2)/(1-(n:ℝ)⁻¹) := by
    rw [← sin_sq]
    exact div_pos (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,pi_pos])))
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith)))
  have hframe : 0 ≤ delta (Fin m) n h.q₀ →
      h.R*(1+delta (Fin m) n h.q₀) - h.P*delta (Fin m) n h.q₀ ≤
        expectedFrame (stdGaussian E) o v ((1-cos r^2)/(1-(n:ℝ)⁻¹)) (h.t / √(n:ℝ)) := by
    rw [h.cap]
    exact h.frame.frame o v hn hdpos (div_nonneg h.ht hpos.le) hc.1 hu
  let ξ := frameScore F B h.t
  let e := frameExcess F B h.t h.p.base
  have hξ (i) : 0 ≤ ξ i := SignedCross.ξ_nonneg _ _ _ _ _
  have he (i) : 0 ≤ e i := le_max_left _ _
  have hsplit (i) : ξ i ^ 2 ≤ h.p.base + e i :=
    sub_le_iff_le_add'.mp (le_max_right _ _)
  have hd' (c) : (F c).d = 1-h.scores.α := by
    rw [hd,h.scores.calibration.param,capParameter]
    have h₁ : 0 < (n:ℝ)-1 := by linarith
    have h₂ : 0 < 1-(n:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
    have h₃ : 0 < (n:ℝ) := by linarith
    field_simp
    ring
  have hcross (i) : pair F i ≤ h.scores.σ B i * ξ i := by
    have hr₀ := h.scores.rows B i.1 (hsig i.1) (fun j => by rw [← hv i.1]; exact (F i.1).unit j)
    exact SignedCross.cross (hsig i.1) (hv i.1) (hd' i.1) h.band h.scores.calibration.t_pos
      i.2.1 i.2.2 (hr₀.nonneg i.2) (hr₀.second i.2)
  have hδ : h.δ₀ < delta (Fin m) n h.q₀ := by
    by_contra! hle
    have hp := SignedTangent.H_pos hn' h.band
    have hl := SignedTangent.L_pos hn' h.band
    have hC := SignedTangent.C_pos hn' h.band
    obtain ⟨_,hm,hf,hg⟩ := X.overhead hs hc hinj hac o h.hk hv hd hk₀
      (div_nonneg h.ht hpos.le) ht hp hl hC h.hβ hk' hroot h.hh hl₀ h.hA₀ h.hl ha hb
      h.ha₀ h.hb₀ hle
    have hx : FrameBudget.signed F (weights (stdGaussian E) B) ≤ h.p.x := by
      rcases h.regime with ⟨hx,_⟩ | ⟨hs,hx,_⟩
      · exact hf.1.trans hx
      · exact (hg hs).1.trans hx
    obtain ⟨hψ,hcov,hsq,hloss,hsecond,herr⟩ := h.scores.bounds
      (w := weights (stdGaussian E) B) hsig (fun c i => by rw [← hv c]; exact (F c).unit i)
      (fun c => (X.positive c).le) (hs.fan.interior_sum hac)
      (fun c => X.loss_nonneg c) (X.loss_avg.le.trans hm) hx hv hd' hcross
    exact X.contradiction hs hc hinj hac o h.hk hv hd hk₀ (div_nonneg h.ht hpos.le) ht
      hp hl hC h.hβ hk' hroot h.hh hl₀ h.hA₀ h.hl ha hb h.ha₀ h.hb₀
      hle h.p h.regime h.cost hframe ξ (h.scores.ψ B) e (h.scores.σ B) h.rho hsq hξ hψ he
      hcross hcov hloss hsecond hsplit herr h.positive h.gate
  simp only [delta, Fintype.card_fin] at hδ
  have hu : capParameter n r < n := by
    have hsin := sin_pos_of_pos_of_lt_pi hr.1 (by linarith [hr.2,pi_pos])
    exact mul_lt_of_lt_one_right (by linarith : 0 < (n:ℝ))
      (by linarith [sq_pos_of_pos hsin,sin_sq_add_cos_sq r] : cos r ^ 2 < 1)
  exact strict_covering h.hq (by exact_mod_cast (show 0 < n by omega))
    (h.regular.price_bound (by omega) hK hu h.band h.scores.calibration.t_pos h.hroot h.cap) hδ

end Test


theorem UnitCapCover.strict_of_frame [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    [Nonempty ι] {v : ι → E} (hc : UnitCapCover v r) (hd : finrank ℝ E = n) (hn : 6 < n)
    (hr : r ∈ Set.Ioo 0 (π/2)) (hk : 1 < capParameter n r) (hi : Nonempty (FrameTest n r)) :
    regularPrice n (capParameter n r) < Fintype.card ι := by
  classical
  let _ : NeZero n := ⟨by omega⟩
  let _ := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let m := Fintype.card (Set.range v)
  let e : Fin m ≃ Set.range v := (Fintype.equivFin _).symm
  let w : Fin m → E := fun i => (e i).val
  have hinj : Function.Injective w := Subtype.val_injective.comp e.injective
  have heq : Set.range w = Set.range v := by
    ext x
    exact ⟨by rintro ⟨i,rfl⟩; exact (e i).property,
      fun hx => ⟨e.symm ⟨x,hx⟩, by simp [w]⟩⟩
  have hw : UnitCapCover w r := by
    constructor
    · intro i
      obtain ⟨j, hj⟩ := (e i).property
      exact (congrArg norm hj).symm.trans (hc.1 j)
    · intro x hx
      obtain ⟨i, hi⟩ := hc.2 x hx
      have hmem : v i ∈ Set.range w := by rw [heq]; exact Set.mem_range_self i
      obtain ⟨j, hj⟩ := hmem
      exact ⟨j, by rwa [hj]⟩
  have hm : m ≤ Fintype.card ι := Fintype.card_range_le v
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Nonempty (Fin m) := ⟨e.symm ⟨v i, Set.mem_range_self i⟩⟩
  refine lt_of_lt_of_le ?_ (show (m : ℝ) ≤ Fintype.card ι by exact_mod_cast hm)
  by_contra! hbad
  have hcos := Real.cos_pos_of_mem_Ioo (show r ∈ Set.Ioo (-(π/2)) (π/2) from
    ⟨by linarith [hr.1, Real.pi_pos], hr.2⟩)
  obtain ⟨l, B, hs⟩ := hw.exists_supported_fan (by linarith [hr.2, Real.pi_pos]) hcos hd (by omega)
  obtain ⟨F, hF⟩ := active_chambers hs hw hr hk le_rfl
  obtain ⟨h⟩ := hi
  exact hbad.not_gt (h.strict hd hs hw hinj (fun i => (hF i).1) (fun i => (hF i).2.2.1)
    (fun i => (hF i).2.1) hn hr hk)

end SphericalCovering
