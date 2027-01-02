module

public import ChartEarlyWideTests
import all ChartHighRegularMass
import all ChartJetWeights
import all ChartEarlySignedMoments

@[expose] public section
namespace SphericalCovering.ChartEarly.MeanWindow
open ChartMiddle ChartMiddle.Cost ChartMiddle.Coupled ChartHighQuotient
open ChartHighRegular (modelPower)
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartEarly.Concentration.Jet (load Anchors)
open Wide (starts middle region stage20 testRatio lead)

structure Window where
  left : ℚ
  right : ℚ
  E : Bool → Box
  L : Bool → Box
  cubes : Bool → Pattern → Box
  den : Box
  zero : Pattern → Box
  scaleLimits : ℚ × ℚ
  cp : Bool → Anchors
  data : ℕ → Bool → Pattern → Dyad

open Window
open ChartMiddle.Regular (sub scale product)

def cubic (i : Window) (p : Pattern) := sub (product Regular.Q (cubes i true p)) (scale (1/6) (cubes i false p))
def row (i : Window) : Cost.Data := ⟨59/50,101/1000,57/40,14/10000,148000000000,5,lead (E i),lead (L i),cubic i⟩

/-- Each translated panel has a different center and scale but uses the
same common anchor. The companion chamber is needed only through degree 6. -/
def centerQ (i : Window) := (left i+right i-2)/80
def slopeQ (i : Window) := (right i-left i)/80
def offset (i : Window) := (centerQ i-middle)/radius 365 middle
def widthQ (i : Window) := slopeQ i/radius 365 (centerQ i)
def windowStart (i : Window) := load (cp i false) (cp i true)

def transferred (i : Window) (j : Bool) :=
  Concentration.Jet.check 41 (JetBall.move 365 74 middle starts (offset i) j) (cp i j)

def rawModel (i : Window) (m : ℕ) (j : Bool) := ChartHighAnchor.evaluate
  (JetBall.column 365 74 (centerQ i) (windowStart i j) m) (widthQ i) 74

def scaleModel (i : Window) (m : ℕ) :=
  let v := JetBall.Weights.invPi
  let slope := radius 365 (centerQ i)*widthQ i
  modelPower (Model.affine ((rat ((1-centerQ i)/2)).mul v) ((rat (-slope/2)).mul v)) ((41-m)/2)

def normalized (i : Window) (m : ℕ) (j : Bool) :=
  let linked := if j then (rawModel i m true).sub ((Compute.scalar m).mul (rawModel i m false))
    else rawModel i m false
  ((Compute.scalar (2^90)).mul (scaleModel i m)).mul linked

def aModel (i : Window) := Model.affine (rat (centerQ i)) (rat (slopeQ i))
def bank (i : Window) : Bank := fun m j p => (data i m j p).model

def seeds (i : Window) := [33,35,37,39,41].all fun m => [false,true].all fun j =>
  ChartHighRegular.accepts (normalized i m j) (bank i m j [])

def ratios (i : Window) (j : Bool) :=
  let d := bank i 41 j []
  testRatio (Compute.E (bank i) 41 j) d (E i j) && testRatio (Compute.L (bank i) 41 j) d (L i j) &&
  (Regular.patterns 6).all fun p =>
    if p.sum = 6 ∧ p.SortedGE then testRatio (bank i 41 j p) d (cubes i j p) else true

def within (i : Window) (p : Pattern) (I : Box) :=
  let d := bank i 41 false p
  decide (0 < I.lo ∧ 0 < I.hi) && le (rat (I.lo*(scaleLimits i).2)) d.lower &&
    le d.upper (rat (I.hi*(scaleLimits i).1))

def amounts (i : Window) := within i [] (den i) &&
  (Regular.patterns 8).all fun p => if p.sum = 8 ∧ p.SortedGE then within i p (zero i p) else true

structure Accepted (i : Window) : Prop where
  moved : ∀ j, transferred i j = true
  bases : seeds i = true
  regular : Compute.accepts 41 (bank i) (aModel i) = true
  normal : ∀ t < 8, Sharp.Ordinary.testRow (bank i) (aModel i) t = true
  quotes : ∀ j, ratios i j = true
  raw : amounts i = true

open ChartGaussian ChartGaussian.Moments ChartMiddle ChartMiddle.Cost ChartQuotient ChartHighQuotient Real
open ChartGaussian.Moments.Mass.Taylor ChartGaussian.Moments.Mass.Taylor.Grid
open ChartEarly.Concentration.Jet (advance check_sound)
open ChartHighRegular (record coord unscale_iff scaling scaled)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

noncomputable section
variable {i : Window} {a z c x u : ℝ} {p : Pattern} {I : Box} {F : Base}

def table (i : Window) : Coupled.Table := fun m j p => (data i m j p).ball
def affine (i : Window) := Ball.affine (centerQ i) (slopeQ i)
def panel (i : Window) := JetBall.panel 365 74 (centerQ i) (windowStart i)

lemma fits (i : Window) : Coupled.Fits (bank i) (table i) := fun _ _ _ => Coupled.Dyad.fits _
lemma aFits (i : Window) : (aModel i).Fits (affine i) := Model.affine_at (rat_at _) (rat_at _)

def InRange (i : Window) : Prop :=
    0 ≤ centerQ i ∧ centerQ i ≤ 34/100 ∧ 0 ≤ offset i ∧ offset i ≤ 27/100 ∧
    0 < slopeQ i ∧ |widthQ i| < 1 ∧ 0 < centerQ i-slopeQ i ∧ centerQ i+slopeQ i < 1 ∧
    0 < (scaleLimits i).1 ∧ 0 < (scaleLimits i).2 ∧
    (scaleLimits i).1^2 ≤ 2^180*(1-(centerQ i+slopeQ i))^40/(2*Regular.piHi)^41 ∧
    2^180*(1-(centerQ i-slopeQ i))^40/(2*Regular.piLo)^41 ≤ (scaleLimits i).2^2

instance (i : Window) : Decidable (InRange i) := by unfold InRange; infer_instance

private lemma chain (hi : InRange i) (ok : Accepted i) : Chain 41 (panel i) := by
  have step : Chain 41 region := by
    have active {m : ℕ} (hm : Active 41 m) : Active 45 m := ⟨hm.1.trans (by decide),hm.2⟩
    have ready {p : Panel} (h : p.Ready 45) : p.Ready 41 :=
      ⟨h.radius,fun m hm => h.valid m (active hm),fun j m hm => h.rows j m (active hm)⟩
    have restrict {p : Panel} (h : Chain 45 p) : Chain 41 p := by
      induction h with
      | start p hr hc hi => exact .start p (ready hr) hc (fun j m hm => hi j m (active hm))
      | step _ p hr z hz hc hp ih => exact .step ih p (ready hr) z hz hc (fun j m hm => hp j m (active hm))
    exact restrict stage20
  obtain ⟨hl,hu,hz,hz',_⟩ := hi
  have hn : Root 365 := ⟨by decide,by decide⟩
  have hp : 0 < radius 365 middle := radius_pos hn (center_bounds hn (by decide : 20 ≤ 25)).1
  have he : centerQ i = middle+radius 365 middle*offset i := by
    rw [offset,mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  refine advance hn ⟨by decide,by decide⟩ step hl hu hz hz' he ?_
  intro j m hm
  cases j
  · exact check_sound (s := JetBall.move 365 74 middle starts (offset i)) (j := false) (ok.moved false) hm
  · exact check_sound (s := JetBall.move 365 74 middle starts (offset i)) (j := true) (ok.moved true) hm

private lemma scale_fits (i : Window) (m : ℕ) : (scaleModel i m).Fits (scaling (panel i) (widthQ i) 41 m) := by
  apply ChartHighRegular.power_fits
  apply Model.affine_at
  · have hv := (rat_at ((1-centerQ i)/2)).mul JetBall.Weights.invPi_mem
    push_cast at hv
    rw [show (1-(panel i).c)/(2*π) = (1-(centerQ i:ℝ))/2*π⁻¹ by simp only [panel,JetBall.panel]; ring]
    exact hv
  · have hv := (rat_at (-(radius 365 (centerQ i)*widthQ i)/2)).mul JetBall.Weights.invPi_mem
    rw [Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_ofNat] at hv
    rw [show -((panel i).r*(widthQ i:ℝ))/(2*π) = -((radius 365 (centerQ i):ℝ)*(widthQ i:ℝ))/2*π⁻¹ by
      simp only [panel,JetBall.panel]; ring]
    exact hv

private lemma normalized_fits (i : Window) (m : ℕ) (j : Bool) :
    (normalized i m j).Fits (scaled (panel i) (widthQ i) 41 (Ball.scalar (2^90)) m j) := by
  have h := Coupled.Compute.scalar_fits (2^90)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  apply (h.mul (scale_fits i m)).mul
  cases j
  · exact ChartHighAnchor.evaluate_fits _ _ _
  · exact (ChartHighAnchor.evaluate_fits _ _ _).sub
      ((Coupled.Compute.scalar_fits m).mul (ChartHighAnchor.evaluate_fits _ _ _))

private lemma coord_eq (hi : InRange i) (z : ℝ) :
    coord (panel i) (widthQ i) z = (centerQ i:ℝ)+(slopeQ i:ℝ)*z := by
  have hr : 0 < (radius 365 (centerQ i):ℝ) :=
    Rat.cast_pos.mpr (radius_pos ⟨by decide,by decide⟩ (hi).1)
  simp only [coord,panel,JetBall.panel,widthQ,Rat.cast_div]
  rw [← mul_assoc,mul_div_cancel₀ _ hr.ne']

def Seeds (i : Window) (z a : ℝ) (F : Base) := ∀ m ∈ [33,35,37,39,41], ∀ j,
  (table i m j []).Has z (2^90*Mass.factor 41 a*F (1-a) a m j)

private lemma records (hi : InRange i) (ok : Accepted i) (hz : |z| ≤ 1) :
    Certified (Seeds i z (coord (panel i) (widthQ i) z)) := by
  let a := coord (panel i) (widthQ i) z
  let c := 2^90*Mass.factor 41 a
  let build := fun m j => record (panel i) 41 (widthQ i) z c (fun d j => table i d j []) m j
  have hc := chain hi ok
  have ht : |(widthQ i:ℝ)| < 1 := by exact_mod_cast (hi).2.2.2.2.2.1
  have hu : |(widthQ i:ℝ)*z| < 1 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans_lt ht
  have ha : 0 < 1-a := (hc.valid (show Active 41 41 from ⟨le_rfl,rfl⟩) hu).1
  have hp : 0 < c := by unfold c Mass.factor; positivity
  refine ⟨[33,35,37,39,41].flatMap (fun m => [false,true].map (build m)),?_,?_⟩
  · intro d hd
    obtain ⟨m,hm,hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hd
    have h₀ : Active 41 m := by simp at hm; unfold Mass.Taylor.Active; omega
    apply ChartHighRegular.valid hc hz ht hp
      (fun _ => div_nonneg (Nat.cast_nonneg _) JetBall.pos.le) h₀ j
    intro x hx
    unfold c a
    rw [show 2^90*Mass.factor 41 (coord (panel i) (widthQ i) z)*(x/Mass.factor m (coord (panel i) (widthQ i) z)) =
      2^90*(Mass.factor 41 (coord (panel i) (widthQ i) z)/Mass.factor m (coord (panel i) (widthQ i) z))*x by ring]
    exact ChartHighRegular.accepts_sound hz (normalized_fits i m j) (fits i ..)
      (List.all_eq_true.mp (List.all_eq_true.mp ok.bases m hm) j hj)
      (((Ball.scalar_has z _).mul (ChartHighRegular.ratio ha h₀ hz) hz).mul hx hz)
  · intro F hf m hm j
    exact (unscale_iff hp).mp (hf _ (List.mem_flatMap.mpr
      ⟨m,hm,List.mem_map_of_mem (f := build m) (by cases j <;> simp)⟩))

structure Witness (i : Window) (u z : ℝ) (F : Base) : Prop where
  unit : |z| ≤ 1
  equation : off 41 u = (centerQ i:ℝ)+(slopeQ i:ℝ)*z
  range : off 41 u ∈ Set.Icc ((centerQ i:ℝ)-slopeQ i) ((centerQ i:ℝ)+slopeQ i)
  lower : 0 ≤ off 41 u
  upper : off 41 u < 1
  base : Seeds i z (off 41 u) F

lemma enclose {check : Base → Prop} (hi : InRange i) (ok : Accepted i)
    (hu : u ∈ Set.Icc (left i:ℝ) (right i:ℝ))
    (f : ∀ z F, Witness i u z F → check F) : Certified check := by
  let z := (off 41 u-centerQ i)/slopeQ i
  have ⟨_,_,_,_,hp,_,hl,hr,_⟩ := hi
  have hv := Rat.cast_pos (K := ℝ) |>.mpr hp
  have he : off 41 u = (centerQ i:ℝ)+(slopeQ i:ℝ)*z := by unfold z; rw [mul_div_cancel₀ _ hv.ne']; ring
  have hh : off 41 u ∈ Set.Icc ((centerQ i:ℝ)-slopeQ i) ((centerQ i:ℝ)+slopeQ i) := by
    norm_num [off,centerQ,slopeQ]; constructor <;> linarith only [hu.1,hu.2]
  have hz : |z| ≤ 1 := by
    unfold z; rw [abs_le,le_div_iff₀ hv,div_le_iff₀ hv]; constructor <;> linarith only [hh.1,hh.2]
  obtain ⟨d,hD,hd⟩ := records hi ok hz
  refine ⟨d,hD,?_⟩
  intro F hf
  have h := hd F hf
  rw [coord_eq hi,← he] at h
  exact f z F ⟨hz,he,hh,le_trans (by exact_mod_cast hl.le) hh.1,hh.2.trans_lt (by exact_mod_cast hr),h⟩

private lemma scaler (hi : InRange i) (ha : a ∈ Set.Icc ((centerQ i:ℝ)-slopeQ i) ((centerQ i:ℝ)+slopeQ i))
    (h₁ : a < 1) :
    2^90*Mass.factor 41 a ∈ Set.Icc ((scaleLimits i).1:ℝ) ((scaleLimits i).2:ℝ) := by
  have hp : 0 < 1-a := sub_pos.mpr h₁
  have he : (2^90*Mass.factor 41 a)^2 = 2^180*(1-a)^40/(2*π)^41 := by
    rw [Mass.factor,mul_pow,div_pow,mul_pow,← pow_mul,show 90*2 = 180 by decide,
      pow_right_comm _ 41 2,pow_right_comm _ 41 2,sq_sqrt hp.le,sq_sqrt (by positivity)]
    rw [show (1-a)^41 = (1-a)^40*(1-a) by ring]
    field_simp
  have hq : 0 < 2^90*Mass.factor 41 a := by unfold Mass.factor; positivity
  obtain ⟨_,_,_,_,_,_,_,hm,_,ht,hl,hu⟩ := hi
  have hL := Rat.cast_le (K := ℝ) |>.mpr hl
  have hU := Rat.cast_le (K := ℝ) |>.mpr hu
  push_cast at hL hU
  have hb : 0 < 1-((centerQ i:ℝ)+slopeQ i) := sub_pos.mpr (by exact_mod_cast hm)
  obtain ⟨hπ₀,hπ₁⟩ := Regular.pi_mem
  have hπ : 0 < (Regular.piLo:ℝ) := by norm_num [Regular.piLo]
  constructor
  · apply le_of_sq_le_sq _ hq.le
    rw [he]
    apply hL.trans
    gcongr; exact ha.2
  · apply le_of_sq_le_sq _ (Rat.cast_nonneg.mpr ht.le)
    rw [he]
    refine le_trans ?_ hU
    gcongr; exact ha.1

private lemma within_at (ht : within i p I = true) (hz : |z| ≤ 1)
    (hc : c ∈ Set.Icc ((scaleLimits i).1:ℝ) ((scaleLimits i).2:ℝ)) (hp : 0 < c)
    (hx : (table i 41 false p).Has z (c*x)) : Regular.At I x := by
  simp only [within,Bool.and_eq_true,decide_eq_true_eq] at ht
  have hh := hx.bounds hz (show z = (-1+1)/2+(1- -1)/2*z by ring)
  have hl := (le_at (rat_at _) (fits i 41 false p).lower ht.1.2).trans hh.1
  have hu := (le_abs_self _).trans (hh.2.trans (le_at (fits i 41 false p).upper (rat_at _) ht.2))
  push_cast at hl hu
  constructor
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_comm c]
    exact (mul_le_mul_of_nonneg_left hc.2 (Rat.cast_nonneg.mpr ht.1.1.1.le)).trans hl
  · apply le_of_mul_le_mul_left _ hp
    rw [mul_comm c I.real.hi]
    exact hu.trans (mul_le_mul_of_nonneg_left hc.1 (Rat.cast_nonneg.mpr ht.1.1.2.le))

theorem Accepted.zero_at (ok : Accepted i) (hi : InRange i)
    (hu : u ∈ Set.Icc (left i:ℝ) (right i:ℝ)) :
    Certified (fun F => Regular.At (den i) (F (1-off 41 u) (off 41 u) 41 false) ∧
      ∀ (v : Fin 41 → ℕ) (p : Pattern), Regular.Shape v p → p.SortedGE → p.sum = 8 →
        Regular.At (zero i p) (Moments.positive F (1-off 41 u) (off 41 u) v)) := by
  refine enclose hi ok hu ?_
  intro z F h
  have he := scaler hi h.range h.upper
  have hp : 0 < 2^90*Mass.factor 41 (off 41 u) := by have := sub_pos.mpr h.upper; unfold Mass.factor; positivity
  have ht := ok.raw
  rw [amounts,Bool.and_eq_true] at ht
  refine ⟨within_at ht.1 h.unit he hp (h.base 41 (by simp) false),?_⟩
  intro v p hs hs' hd
  have hv := List.all_eq_true.mp ht.2 p (Regular.patterns_mem hs.positive hd.le)
  rw [ite_eq_left ⟨hd,hs'⟩] at hv
  have hb : (affine i).Has z (off 41 u) := by rw [h.equation]; exact Ball.affine_has _ _ _
  have hs₀ : Sharp.Ordinary.Seeds (table i) F z (off 41 u) (2^90*Mass.factor 41 (off 41 u)) := by
    intro m hm
    exact h.base m (by simp [Sharp.Ordinary.active] at hm; simp; omega) false
  exact within_at hv h.unit he hp (Sharp.Ordinary.checked_octic
    (Sharp.Ordinary.checked (fits i) (aFits i) ok.normal) h.unit hb h.lower h.upper hs₀ hs hs' hd)

open ChartGaussian.Inversion ChartGaussian.TestData
open Signed.Window (test_sound sum_six)

private lemma context (ok : Accepted i) (h : Witness i u z F) :
    Coupled.Context (table i) (affine i) F 41 (off 41 u) u z (2^90*Mass.factor 41 (off 41 u)) := by
  refine ⟨Coupled.Compute.checked (fits i) (aFits i) ok.regular,by decide,h.unit,?_,h.lower,h.upper,?_,?_,?_⟩
  · rw [h.equation]; exact Ball.affine_has _ _ _
  · intro m hm hl hn j
    exact h.base m (by simp; omega) j
  · norm_num [off]; ring
  · intro j
    have ht := ok.quotes j
    simp only [ratios,testRatio,ChartHighQuotient.check,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hp : 0 < (bank i 41 j []).lower.span.lo :=
      div_pos (sub_pos.mpr (by exact_mod_cast ht.1.1.1.1)) JetBall.pos
    exact hp.trans_le (JetBall.has_iff.mp (fits i 41 j []).lower).1

private lemma orbit_at (ok : Accepted i) (h : Witness i u z F) (j : Bool)
    (w : Fin 4 ↪ Fin 41) :
    Regular.At (E i j) (eValue (regular F u j) w) ∧ Regular.At (L i j) (lValue (regular F u j) w) := by
  have ht := ok.quotes j
  simp only [ratios,Bool.and_eq_true] at ht
  obtain ⟨he,hl⟩ := (context ok h).orbit j w
  exact ⟨(test_sound (Coupled.Compute.E_fits (fits i) 41 j) (fits i ..) ht.1.1).mem h.unit he,
    (test_sound (Coupled.Compute.L_fits (fits i) 41 j) (fits i ..) ht.1.2).mem h.unit hl⟩

private lemma cube_at (ok : Accepted i) (h : Witness i u z F) (j : Bool)
    {v : Fin 41 → ℕ} (hp : p.SortedGE) (hs : Regular.Shape v p) (ht : p.sum = 6) :
    Regular.At (cubes i j p) (regular F u j v) := by
  have hh := ok.quotes j
  simp only [ratios,Bool.and_eq_true] at hh
  have hc := List.all_eq_true.mp hh.2 p (Regular.patterns_mem hs.positive ht.le)
  rw [ite_eq_left ⟨ht,hp⟩] at hc
  exact (test_sound (fits i ..) (fits i ..) hc).mem h.unit ((context ok h).raw j hs hp (Or.inr ht))

private lemma blocks (ok : Accepted i) (h : Witness i u z F) (σ : Setoid (Slot 3)) :
    (Cost.select 41 (cubic i) σ).Contains (tangentQ (5/2) * block (n := 41) (regular F u true) σ -
      block (n := 41) (regular F u false) σ / 6) := by
  unfold block
  split
  · next hσ =>
    let A := hσ.choose
    obtain ⟨p,hs,hp,he⟩ := Regular.to_pattern (powers A)
    have hsum := sum_six he
    have hz := Regular.shape_of_perm hp he
    have ha : Setoid.ker A = σ := hσ.choose_spec
    have eq := select_compatible 41 (cubic i) A p hs hp he
    rw [ha] at eq
    rw [eq]
    have hh := (Regular.tangent_at.2.product (cube_at ok h true hs hz hsum)).sub
      ((cube_at ok h false hs hz hsum).scale (a := 1/6) (by norm_num))
    push_cast at hh
    rw [show ∀ x : ℝ, 1/6*x = x/6 from fun x => by ring] at hh
    exact hh
  · next hσ =>
    have he : ¬ ∃ p, represents 41 σ p := by
      rintro ⟨p,A,hA,_⟩; exact hσ ⟨A,hA⟩
    simp [Cost.select,he,Enclosure.Contains]

theorem Accepted.ledger_checks (ok : Accepted i) (hi : InRange i)
    (hu : u ∈ Set.Icc (left i:ℝ) (right i:ℝ)) (w : Fin 4 ↪ Fin 41) :
    Certified (fun F => RegularChecks F (((row i).choice w).input 6 (row i).δ) u) := by
  refine enclose hi ok hu ?_
  intro z F h
  obtain ⟨he,hl⟩ := orbit_at ok h true w
  obtain ⟨he',hl'⟩ := orbit_at ok h false w
  have h₁ := (Regular.tangent_at.1.product he).sub (he'.scale (a := 1/2) (by norm_num))
  have h₂ := (Regular.tangent_at.1.product hl).sub (hl'.scale (a := 1/2) (by norm_num))
  push_cast at h₁ h₂
  rw [show ∀ x : ℝ, 1/2*x = x/2 from fun x => by ring] at h₁ h₂
  exact ⟨h₁,h₂,blocks ok h⟩

end
end SphericalCovering.ChartEarly.MeanWindow
