module

public import ChartEarlyWidePrice
public import ChartEarlyConcentrationRadius

@[expose] public section
namespace SphericalCovering.ChartEarly.PanelCells
open Real Set ChartConcentration ChartFixed Concentration
open FixedBox (nat point nat_at point_at)

open Wide (poly coefficients value at_rat interpolate)

/-- Each block has one common exit-error bound, its own integer key
sequence and one price comparison on the entire covered interval. -/
structure Block where
  site : ℕ
  key : ℕ → ℕ
  drift : ℕ → ℤ
  delta : ℤ
  error : ℤ

variable (b : Block)

def amount (k : ℕ) : ℤ := ⌈value ((k:ℚ)/2000-6) coefficients*10^12⌉

def probe (i k : ℕ) : Cell :=
  ⟨b.site+i,(k:ℤ)*500000000,amount k,b.delta,b.error,b.drift i⟩

def sample (i : ℕ) := probe b i (b.key i)

def tests (i : ℕ) :=
  let p := sample b i
  let q := probe b i (b.key (i+1))
  p.pass 41 && le (q.bound 41) (point p.delta) &&
    le (nat 3) (((p.C 41).mul (p.h 41).sq).mul (p.slope 41))

set_option maxRecDepth 30000
set_option maxHeartbeats 6000000

noncomputable section
variable {b} {i : ℕ} {r K M : ℝ}

def endK (b : Block) (i : ℕ) := (b.key i:ℝ)/2000

private lemma amount_bound (k : ℕ) : poly ((k:ℝ)/2000-6) coefficients ≤ val (amount k) := by
  have h := Rat.cast_le (K := ℝ) |>.mpr (Int.le_ceil (value ((k:ℚ)/2000-6) coefficients*10^12))
  rw [Rat.cast_mul,← at_rat] at h
  push_cast at h
  rw [val,le_div_iff₀ (by norm_num [FixedBox.S] : (0:ℝ) < FixedBox.S)]
  norm_num [FixedBox.S,amount] at h ⊢
  exact h

private lemma interpolated (s : Reference 41) {x y δ : ℝ}
    (h₀ : 6 ≤ x) (h₁ : x < y) (hk : K ∈ Icc x y) (h : regularPrice 41 K ≤ poly (K-6) coefficients)
    (hl : poly (x-6) coefficients*s.ψ⁻¹-41+41*s.C*s.h*(s.h/x-s.l) ≤ δ)
    (hu : poly (y-6) coefficients*s.ψ⁻¹-41+41*s.C*s.h*(s.h/y-s.l) ≤ δ) :
    s.budget K ≤ δ := by
  let a := (y-K)/(y-x)
  let b := (K-x)/(y-x)
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hk.2) (sub_nonneg.mpr h₁.le)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hk.1) (sub_nonneg.mpr h₁.le)
  have hp := sub_pos.mpr h₁
  have hs : a+b = 1 := by unfold a b; field_simp; ring
  have he : a*x+b*y = K := by unfold a b; field_simp; ring
  have hr := interpolate h₀ h₁.le ha hb hs
  rw [he] at hr
  have hl' := mul_le_mul_of_nonneg_left hl ha
  have hu' := mul_le_mul_of_nonneg_left hu hb
  have hc := mul_le_mul_of_nonneg_right (h.trans hr) (inv_nonneg.mpr s.ψpos.le)
  have hx : 0 < x := by linarith
  have hy : 0 < y := hx.trans h₁
  have hK : 0 < K := hx.trans_le hk.1
  have hm : s.h/K ≤ a*(s.h/x)+b*(s.h/y) := by
    have hm : a*(s.h/x)+b*(s.h/y)-s.h/K = s.h*(K-x)*(y-K)/(K*x*y) := by
      unfold a b; field_simp; ring
    exact sub_nonneg.mp (hm.symm ▸ div_nonneg (mul_nonneg (mul_nonneg s.hpos.le
      (sub_nonneg.mpr hk.1)) (sub_nonneg.mpr hk.2)) (by positivity))
  have hd := mul_le_mul_of_nonneg_left hm (show 0 ≤ 41*s.C*s.h by have := s.Cpos; have := s.hpos; positivity)
  rw [Reference.budget,Nat.cast_ofNat,div_eq_mul_inv]
  linarith only [hc,hd,hl',hu',hs,show (a+b)*δ = δ by rw [hs,one_mul],
    show (a+b)*(41*s.C*s.h*s.l) = 41*s.C*s.h*s.l by rw [hs,one_mul]]

private lemma mass (s : Reference 41) (hq : 3 ≤ s.Q) {δ : ℝ}
    (hδ : δ ≤ 0.128) (hm : M ∈ Icc (0:ℝ) 0.15) (hs : δ ≤ 0.989*M) :
    s.eta δ < 1 ∧ s.fSq δ/s.Q+s.eta δ ≤ 1 ∧ s.fSq δ ≤ M := by
  have hη : s.eta δ ≤ 0.21 := by
    rw [Reference.eta,div_le_iff₀ s.hpos,sqrt_le_iff,div_le_iff₀ s.curvature_pos]
    unfold Reference.Q at hq
    exact ⟨by have := s.hpos; positivity,by linarith only [hδ,hq,mul_nonneg (sq_nonneg s.h) s.knonneg]⟩
  have h₁ : s.step δ (s.eta δ) ≤ 0.014 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (mul_pos (mul_pos (by norm_num) s.Q_pos)
      (by linarith))).mpr ?_)
    linarith only [hδ,mul_le_mul (by linarith only [hq] : 12 ≤ 4*s.Q)
      (sub_le_sub_left hη 1) (by norm_num) (by linarith only [hq])]
  have h₂ : s.step δ (s.step δ (s.eta δ)) ≤ 0.011 := by
    refine (min_le_right _ _).trans ((div_le_iff₀ (mul_pos (mul_pos (by norm_num) s.Q_pos)
      (by linarith))).mpr ?_)
    linarith only [hδ,mul_le_mul (by linarith only [hq] : 12 ≤ 4*s.Q)
      (sub_le_sub_left h₁ 1) (by norm_num) (by linarith only [hq])]
  have hf : s.fSq δ ≤ M := by
    rw [Reference.fSq,div_le_iff₀ (by linarith only [h₂])]
    linarith only [hs,mul_le_mul_of_nonneg_right h₂ hm.1]
  have hw : s.fSq δ/s.Q ≤ 0.05 := (div_le_iff₀ s.Q_pos).mpr (by linarith only [hf,hq,hm.2])
  exact ⟨by linarith,by linarith,hf⟩

lemma valid_site (hi : tests b i = true) : valid 41 2000 (sample b i).site = true := by
  have a := hi
  simp only [tests,Cell.pass,Bool.and_eq_true] at a
  exact a.1.1.1.1.1.1.1.1.2

lemma site_inside (hi : tests b i = true) : (sample b i).t ∈ Ico (0:ℝ) 1 := by
  have hv := hi
  simp only [tests,Cell.pass,Bool.and_eq_true,decide_eq_true_eq] at hv
  have he : (sample b i).site < 2000 := hv.1.1.1.1.1.1.1.1.1.2.1
  rw [Cell.t]
  have hu : ((sample b i).site:ℝ) < 2000 := by exact_mod_cast he
  exact ⟨by positivity,by linarith only [hu]⟩

structure Inputs (p : Cell) : Prop where
  h : (p.h 41).Contains (exitH 40 p.t)
  H : (p.H 41).Contains (exitH 41 p.t)
  c : p.c.Contains p.t
  ell : (p.ell 41).Contains (exitEll 41 p.t)
  slope : (p.slope 41).Contains (exitSlope 41 p.t)
  C : (p.C 41).Contains (multiplier 41 p.t)
  tail : (p.tail 41).Contains ((exitPsi 41 p.t)⁻¹)

lemma inputs (hi : tests b i = true) : Inputs (sample b i) := by
  let p := sample b i
  have ht := site_inside hi
  have hi' : p.t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith only [ht.1],ht.2⟩
  have hv := valid_site hi
  have hh : (p.h 41).Contains (exitH 40 p.t) := by
    have h := (ChartFixed.pair hv).1
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h
    exact fun _ => h.mean hi'
  have hH : (p.H 41).Contains (exitH 41 p.t) := by
    have h := (ChartFixed.pair hv).2
    norm_num only [Int.cast_natCast,Nat.cast_ofNat] at h
    exact fun _ => h.mean hi'
  have h₀ : (mean 40 2000 0).Contains (exitH 40 0) := by
    have h := (ChartFixed.pair (by decide +kernel : valid 41 2000 0 = true)).1
    norm_num at h
    exact fun _ => h.mean (by norm_num)
  have hc : p.c.Contains p.t := by
    simpa only [Cell.c,Cell.t,Int.cast_natCast,Nat.cast_ofNat] using grid_at 2000 p.site
  have he : (p.ell 41).Contains (exitEll 41 p.t) :=
    hh.mul (one.sub (((((nat_at 41).sub one).div (nat_at 41)).mul hc).div hH))
  have hg := hh.sub hc
  have hs : (p.slope 41).Contains (exitSlope 41 p.t) :=
    ((one.div (nat_at 41)).sub (hH.mul he)).div (hH.mul hg)
  have hm : (p.C 41).Contains (multiplier 41 p.t) := one.div (hg.mul (he.add (hh.mul hs)))
  refine ⟨hh,hH,hc,he,hs,hm,?_⟩
  rw [psi_inv (by decide : 3 < 41) ht]
  exact ((pow_at (one.sub hc.sq).sqrt _).mul h₀).div (two.mul hh)

private lemma endpoint (s : Reference 41) (k : ℕ)
    (hh : ((sample b i).h 41).Contains s.h) (he : ((sample b i).ell 41).Contains s.l)
    (hc : ((sample b i).C 41).Contains s.C) (hp : ((sample b i).tail 41).Contains (s.ψ⁻¹))
    (ht : le ((probe b i k).bound 41) (point (sample b i).delta) = true) :
    poly ((k:ℝ)/2000-6) coefficients*s.ψ⁻¹-41+41*s.C*s.h*(s.h/(k/2000:ℝ)-s.l) ≤ val b.delta := by
  simp only [Cell.bound,Cell.C,Cell.ell,Cell.h,Cell.gap,Cell.c,Cell.H,Cell.tail,Cell.slope,sample,probe]
    at hh he hc hp ht
  have h := le_sound ht ((((point_at (amount k)).mul hp).sub (nat_at 41)).add
    ((((nat_at 41).mul hc).mul hh).mul ((hh.div (point_at ((k:ℤ)*500000000))).sub he))) (point_at (sample b i).delta)
  refine le_trans (add_le_add (sub_le_sub
    (mul_le_mul_of_nonneg_right (amount_bound k) (inv_nonneg.mpr s.ψpos.le)) le_rfl) le_rfl) ?_
  have hx : ((↑((k:ℤ)*500000000):ℝ)/(FixedBox.S:ℝ)) = (k:ℝ)/2000 := by
    norm_num [FixedBox.S]; ring
  rw [hx] at h
  norm_num [sample,probe,val,FixedBox.S] at h ⊢; exact h

theorem initial (hi : tests b i = true) (h₀ : 6 ≤ endK b i) (h₁ : endK b i < endK b (i+1))
    (hK : regularPrice 41 (capParameter 41 r) ≤ poly (capParameter 41 r-6) coefficients)
    (hδ : val b.delta ≤ 0.128) (hM : M ∈ Icc (0:ℝ) 0.15) (hδ' : val b.delta ≤ 0.989*M)
    (hk : capParameter 41 r ∈ Icc (endK b i) (endK b (i+1))) :
    ∃ z : Initial 41 r, z.t = (sample b i).t ∧ z.e = (val b.error) ∧
      z.ref.fSq z.Δ ≤ M ∧ z.gap ≤ val (b.drift i) := by
  let p := sample b i
  have ha := hi
  simp only [tests,Cell.pass,Bool.and_eq_true] at ha
  obtain ⟨⟨⟨⟨⟨⟨⟨_,hc⟩,hl⟩,_⟩,hm⟩,hg⟩,hu⟩,hq⟩ := ha
  have ht := site_inside hi
  obtain ⟨hh,_,hc',he,hs,hC,hp⟩ := inputs hi
  have test : multiplier 41 p.t*((↑(41:ℕ)+1:ℝ)/(↑(41:ℕ):ℝ)^2) ≤
      2*exitH 40 p.t*(1/(exitH 40 p.t-p.t)+2*0*exitH 40 p.t) := by
    rw [mul_zero,zero_mul,add_zero]
    exact le_sound hc (hC.mul (((nat_at 41).add one).div (nat_at 41).sq))
      ((two.mul hh).mul (one.div (hh.sub hc')))
  let s := referenceAt (by decide : 3 ≤ 41) ht le_rfl test
  have hq' : 3 ≤ s.Q := by
    have h := le_sound hq (nat_at 3) ((hC.mul hh.sq).mul hs)
    rw [Nat.cast_ofNat] at h
    exact h
  have hbudget := interpolated s h₀ h₁ hk hK
    (endpoint (b := b) (i := i) s (b.key i) hh he hC hp hl) (endpoint (b := b) (i := i) s (b.key (i+1)) hh he hC hp hu)
  have herr : s.b*(val b.delta)/s.C ≤ (val b.error)^2 := by
    have hh' := le_sound hm ((hs.mul (point_at p.delta)).div hC) (point_at p.error).sq
    norm_num [p,sample,probe,FixedBox.S,val] at hh' ⊢; exact hh'
  obtain ⟨hη,hcost,hf⟩ := mass s hq' hδ hM hδ'
  have ht' : p.t ∈ Ioo (-1:ℝ) 1 := ⟨by linarith only [ht.1],ht.2⟩
  have hε : 0 ≤ val b.error := by
    have hv := hi
    simp only [tests,Cell.pass,Bool.and_eq_true,decide_eq_true_eq] at hv
    have he : 0 ≤ b.error := hv.1.1.1.1.1.1.1.1.1.2.2.2.2
    exact div_nonneg (by exact_mod_cast he) S_pos.le
  refine ⟨⟨by decide,p.t,0,ht,le_rfl,test,fun _ hc _ => ChartExitGrid.curve_zero (by decide) ht' hc,
    (val b.delta),(val b.error),hε,hbudget,hη,Or.inl ⟨hcost,herr⟩⟩,rfl,rfl,hf,?_⟩
  have hgap := le_sound hg ((((point_at p.delta).div hC).sqrt.add
    ((nat_at 41).sqrt.mul (point_at p.error))).div ((nat_at 41).mul he)).sq (point_at p.drift)
  rw [Initial.gap,displacement,add_zero,one_pow,sub_self,mul_zero,add_zero]
  change ((√((val b.delta)/s.C)+√(↑(41:ℕ):ℝ)*(val b.error))/(↑(41:ℕ)*s.l))^2 ≤ val (b.drift i)
  norm_num [p,sample,probe,FixedBox.S,val] at hgap ⊢; exact hgap

end
end SphericalCovering.ChartEarly.PanelCells
