module

public import ChartMiddleBlockPrice

@[expose] public section
namespace SphericalCovering.ChartMiddle.Block.Site
open Real Set ChartGaussian.TestData ChartQuotient.Input ChartConcentration ChartFixed
open ChartHighTree ChartDerivBox ChartAdaptive ChartMesh ChartProjection ChartEarly.Concentration
open FixedBox (nat point nat_at point_at)

variable {r u : ℝ} {z : Initial 46 r} (s : Site)
set_option maxHeartbeats 1500000

private lemma small (x : Reference 46) (hk : x.k = 0) (hq : 4 ≤ x.Q) :
    x.eta (225/1000) < 1 ∧ x.fSq (225/1000)/x.Q+x.eta (225/1000) ≤ 1 ∧
    x.fSq (225/1000) ≤ 0.229 := by
  have he : x.eta (225/1000) ≤ 1/2 := by
    rw [Reference.eta,hk,zero_add,div_le_iff₀ x.hpos,sqrt_le_iff,div_le_iff₀ (mul_pos x.Cpos x.bpos)]
    unfold Reference.Q at hq
    exact ⟨by have := x.hpos; positivity,by linarith only [hq]⟩
  have hstep (w a b : ℝ) (hw : w ≤ a) (ha : a < 1) (hb : 0 ≤ b) (hu : 225/1000 ≤ b*(4*4*(1-a))) :
      x.step (225/1000) w ≤ b := by
    have hd : 0 < 1-w := by linarith
    have hQ := x.Q_pos
    exact (min_le_right _ _).trans ((div_le_iff₀ (by positivity)).mpr (hu.trans (by gcongr)))
  have h₁ := hstep _ _ 0.029 he (by norm_num) (by norm_num) (by norm_num)
  have h₂ := hstep _ _ 0.015 h₁ (by norm_num) (by norm_num) (by norm_num)
  have hf : x.fSq (225/1000) ≤ 0.229 := by
    unfold Reference.fSq
    rw [div_le_iff₀ (by linarith only [h₂])]
    linarith only [h₂]
  have hb : x.fSq (225/1000)/x.Q ≤ 1/2 := (div_le_iff₀ x.Q_pos).mpr (by linarith only [hf,hq])
  exact ⟨by linarith,by linarith,hf⟩

def checkBudget :=
  let p := s.cell
  le ((p.C 46).mul (((nat 46).add (nat 1)).div (nat 46).sq))
    (((nat 2).mul (p.h 46)).mul ((nat 1).div (p.gap 46))) &&
  le (nat 4) (((p.C 46).mul (p.h 46).sq).mul (p.slope 46)) &&
  le (((p.slope 46).mul (point p.delta)).div (p.C 46)) (point p.error).sq &&
  le (p.shift 46) (point p.drift)

lemma initial (h : s.Facts) (hb : s.checkBudget = true)
    (hp : budget 46 s.t (capParameter 46 r) ≤ 225/1000) :
    ∃ z : Initial 46 r, z.t = s.t ∧ z.e = 0.0088 ∧ z.ref.fSq z.Δ ≤ 0.229 ∧ z.gap ≤ 2/1000 := by
  simp only [checkBudget,Bool.and_eq_true] at hb
  obtain ⟨⟨⟨hc,hq⟩,hm⟩,hg⟩ := hb
  have hn : 3 < 46 := by decide
  have hi : s.t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [h.range.1],h.range.2⟩
  have test : multiplier 46 s.t*((46+1:ℝ)/(46:ℝ)^2) ≤
      2*exitH 45 s.t*(1/(exitH 45 s.t-s.t)+2*0*exitH 45 s.t) := by
    rw [mul_zero,zero_mul,add_zero]
    exact le_sound hc (h.mult.mul (((nat_at 46).add one).div (nat_at 46).sq))
      ((two.mul h.h).mul (one.div h.gap))
  let x := referenceAt (by decide : 3 ≤ 46) h.range le_rfl test
  have hq' : 4 ≤ x.Q := by
    have ht := le_sound hq (nat_at 4) ((h.mult.mul h.h.sq).mul h.slope)
    rw [Nat.cast_ofNat] at ht
    exact ht
  obtain ⟨hη,hcost,hf⟩ := small x rfl hq'
  have herr : x.b*(225/1000)/x.C ≤ 0.0088^2 := by
    have ht := le_sound hm ((h.slope.mul (point_at s.cell.delta)).div h.mult) (point_at s.cell.error).sq
    norm_num [cell,FixedBox.S] at ht
    norm_num; exact ht
  refine ⟨⟨hn,s.t,0,h.range,le_rfl,test,fun _ hu _ => ChartExitGrid.curve_zero hn hi hu,
    225/1000,0.0088,by norm_num,hp,hη,Or.inl ⟨hcost,herr⟩⟩,rfl,rfl,hf,?_⟩
  rw [Initial.gap,displacement,add_zero,one_pow,sub_self,mul_zero,add_zero]
  have ht := le_sound hg ((((point_at s.cell.delta).div h.mult).sqrt.add
    ((nat_at 46).sqrt.mul (point_at s.cell.error))).div ((nat_at 46).mul h.ell)).sq (point_at s.cell.drift)
  norm_num [cell,FixedBox.S] at ht
  norm_num; exact ht

def limits := decide (770 ≤ s.num ∧ s.h.hi ≤ 452000000000 ∧
  1770000000 ≤ s.ref.k₁.lo ∧ s.ref.k₁.hi ≤ 1960000000 ∧
  44000000000 ≤ s.ref.line.lo ∧ 45000000000 ≤ s.ell.lo ∧ s.ref.line.hi ≤ 25*s.ref.k₁.lo)

def trees :=
  evaluate 46 s.frame .kappa (point 480000000) s.plan &&
  verify 46 s.frame .line (point 79000000000) (point 229000000000) (point 38000000000)
    11300000000000 s.plan &&
  verify 46 s.frame .transverse (point 114000000000) (point 229000000000) (point 54800000000)
    11300000000000 s.plan &&
  verify 46 s.frame .correction (point 10000000000) (point 229000000000) (point 4800000000)
    11300000000000 s.plan

lemma components (h : s.Facts) (hl : s.limits = true) (K : ℝ) :
    Components 46 (s.hull K) Coupled.Pilot.box 0.0088 0.00023 0.038 0.0548 0.0048 := by
  rw [limits,decide_eq_true_eq] at hl
  obtain ⟨_,_,hk,hu,ha,hb,hc⟩ := hl
  have hl : 0.00177 ≤ (s.hull K).k₁.lo := by
    norm_num [hull,box,FixedBox.S]; linarith only [show 1770000000 ≤ (s.ref.k₁.lo:ℝ) by exact_mod_cast hk]
  have ht : (s.hull K).k₁.hi ≤ 0.00196 := by
    norm_num [hull,box,FixedBox.S]; linarith only [show (s.ref.k₁.hi:ℝ) ≤ 1960000000 by exact_mod_cast hu]
  have hL : 0.044 ≤ (s.hull K).line.lo := by
    norm_num [hull,box,FixedBox.S]; linarith only [show 44000000000 ≤ (s.ref.line.lo:ℝ) by exact_mod_cast ha]
  have hE : 0.045 ≤ (s.hull K).ell.lo := by
    norm_num [hull,box,FixedBox.S]; linarith only [show 45000000000 ≤ (s.ell.lo:ℝ) by exact_mod_cast hb]
  have hT : (s.hull K).line.hi ≤ 25*(s.hull K).k₁.lo := by
    have hh : (s.ref.line.hi:ℝ) ≤ 25*s.ref.k₁.lo := by exact_mod_cast hc
    norm_num [hull,box,FixedBox.S]; linarith only [hh]
  have hν : nu 46 ≤ 1.4 := by rw [nu,sqrt_le_iff]; norm_num
  have hp : 0 < (s.hull K).k₁.lo := by linarith only [hl]
  have hr : 0.042 ≤ √(s.hull K).k₁.lo := le_sqrt_of_sq_le (by linarith only [hl])
  have hs : 0 < √(s.hull K).k₁.lo := sqrt_pos.mpr hp
  have hi := h.inside K
  have hb := hi.k₁.1.trans hi.k₁.2
  have ho := hi.line.1.trans hi.line.2
  have hw : 0 ≤ (s.hull K).line.lo := by linarith only [hL]
  have hy : 0 ≤ (s.hull K).ell.lo := by linarith only [hE]
  refine ⟨hp,hw,hy,by norm_num [Coupled.Pilot.box],?_,?_,?_,?_,?_,?_⟩
  all_goals dsimp only [Coupled.Pilot.box]
  · rw [div_le_iff₀ hp]; linarith only [hl]
  · rw [div_le_iff₀ (hp.trans_le hb)]
    linarith only [ht,mul_le_mul hL hE (by norm_num) hw]
  · rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_right hν (hw.trans ho),hT,hl]
  · rw [div_le_iff₀ (by positivity)]; linarith only [hν,hr]
  · rw [div_le_iff₀ hs]; linarith only [hr]
  · rw [div_le_iff₀ (by positivity)]; push_cast; linarith only [hl]

lemma charges (h : s.Facts) (hl : s.limits = true) (hQ : s.trees = true)
    (ht : z.t = s.t) (hb : u ∈ Icc (9:ℝ) (10.1)) :
    Charges z u (atGrid (-2494)) 0.229 0.00023 0.038 0.0548 0.0048 := by
  let K := capParameter 46 r
  have hi : (s.hull K).Contains 46 z.t K := by rw [ht]; exact h.inside K
  have hm : (band 46 (9) (10.1)).Contains (ChartRefine.mu 46 u) := by
    norm_num [band,Enclosure.Contains,ChartRefine.mu]; constructor <;> linarith [hb.1,hb.2]
  have hm' : ChartRefine.mu 46 u ∈ Icc (0:ℝ) 1 := by
    norm_num [ChartRefine.mu]; constructor <;> linarith [hb.1,hb.2]
  have href : z.t ∈ Icc s.t s.t := by rw [ht]; exact ⟨le_rfl,le_rfl⟩
  simp only [trees,Bool.and_eq_true] at hQ
  have hM := point_at 229000000000
  have hL := verify_sound (s.fits h K) (point_at _) hM (point_at _) hQ.1.1.2
  have hT := verify_sound (s.fits h K) (point_at _) hM (point_at _) hQ.1.2
  have hJ := verify_sound (s.fits h K) (point_at _) hM (point_at _) hQ.2
  have hκ := (tree (s.fits h K) (point_at 480000000) hQ.1.1.1).sound hi href hm
  norm_num [FixedBox.S] at hκ hL hT hJ hm ⊢
  refine ⟨?_,hL.sound hi href hm hm',hT.sound hi href hm hm',hJ.sound hi href hm hm'⟩
  rw [show atGrid 3584 = 7/8 by norm_num [atGrid]] at hκ
  refine ⟨by norm_num,3/6250,7/8,by norm_num,hκ,?_⟩
  intro c hc
  have hp := kappaOne_pos (by decide : 3 ≤ 46)
    (show c ∈ Ico (0:ℝ) 1 from ⟨(by norm_num : (0:ℝ) ≤ 7/8).trans hc.1,hc.2⟩)
  rw [limits,decide_eq_true_eq] at hl
  obtain ⟨ha,hb,_,hd,_,_,_⟩ := hl
  have hu : kappaOne 46 z.t ≤ 0.002 := hi.k₁.2.trans (by
    norm_num [hull,box,FixedBox.S]; linarith only [show (s.ref.k₁.hi:ℝ) ≤ 1960000000 by exact_mod_cast hd])
  have he : 6*(z.ref.h-z.t) ≤ 7/8-z.ref.h := by
    have hh : z.ref.h ≤ 0.452 := hi.h.2.trans (by
      norm_num [hull,box,FixedBox.S]; linarith only [show (s.h.hi:ℝ) ≤ 452000000000 by exact_mod_cast hb])
    have hf : 770/2000 ≤ z.t := by
      rw [ht]; exact div_le_div_of_nonneg_right (by exact_mod_cast ha) (by norm_num)
    linarith only [hh,hf]
  have ht₀ := ChartEdge.tail_floor (h := z) (by norm_num : (7/8:ℝ) ∈ Ioo 0 1) hc
    (by norm_num : (0:ℝ) ≤ 6) he
  have ht₁ : 64 ≤ exp (6:ℝ) := by
    have ha : 2 ≤ exp (1:ℝ) := by linarith only [add_one_le_exp (1:ℝ)]
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) ha 6
    rw [← exp_nat_mul] at hh; norm_num at hh; exact hh
  refine (pow_le_pow_left₀ (le_max_right _ _) (max_le (sub_le_self _ hp.le |>.trans hu)
    (by norm_num : (0:ℝ) ≤ 0.002)) 2).trans ?_
  linarith only [ht₀,ht₁]

def check := s.checkRef && s.checkBudget && s.limits && s.trees

lemma costs (hc : s.check = true) (hk : 9 ≤ capParameter 46 r) (ht : z.t = s.t)
    (he : z.e = 0.0088) (hf : z.ref.fSq z.Δ ≤ 0.229) (hu : u ∈ Icc (9:ℝ) (10.1)) :
    ChartShared.Costs z u Coupled.Pilot.box := by
  have hl : atGrid (-2494) ≤ 2*cos r^2-1 := by
    have h := hk
    norm_num [capParameter] at h
    norm_num [atGrid]; linarith
  simp only [check,Bool.and_eq_true] at hc
  have h := s.facts hc.1.1.1
  have hx : (s.hull (capParameter 46 r)).Contains 46 z.t (capParameter 46 r) := by
    rw [ht]; exact h.inside _
  have hv := s.components h hc.1.2 (capParameter 46 r)
  rw [← he] at hv
  obtain ⟨κ,L,T,J,hb,hq⟩ := hv.costsAt hx hf hl (s.charges h hc.1.2 hc.2 ht hu)
  exact ⟨κ,L,T,J,_,_,_,_,hb,hq⟩

end SphericalCovering.ChartMiddle.Block.Site
