module

public import AngularBandRays
public import ExteriorConeWeight
public import ExteriorConeConvex
import all ExteriorConeCurvature

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
open Real Set MeasureTheory Exterior.Diagonal Exterior.C16.Cone ConeTransfer AngularBands

variable {K T x : ℝ}

/-- The entire K-dependent coefficient of the projected displacement. -/
noncomputable def amplitude (K : ℝ) := 46 * regularA 46 K

theorem amplitude_mem (hk : K ∈ Icc (6:ℝ) 7) : amplitude K ∈ Icc (0:ℝ) (276/45) := by
  unfold amplitude regularA
  constructor <;> linarith only [hk.1,hk.2]

lemma rayV_eq (hK : 0 < K) : rayV 46 K T x = √K*x - amplitude K*T := by
  rw [rayV,mul_sub,← mul_assoc,mul_div_cancel₀ _ (sqrt_pos.mpr hK).ne']
  simp only [amplitude,Nat.cast_ofNat]

set_option maxHeartbeats 1200000 in
/-- Separate the two signed mixed columns from the tilted means on a
negative ray. These identities use no fitted coefficient bounds. -/
theorem exit_rays (p : Data) (hr : Band.initial.Covers ((46:ℕ):ℝ) K)
    (hb : p.Budgets 46 K) (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5) :
    let φ := p.fields hr hb
    let y₀ := exitScale 46 K x
    let m := T/((-x)*√K)
    let S := rayS 46 K T x
    let c := zMean 46 x (fun y => value p.degree p.C (S y))
    let h := zMean 46 x (fun y => value p.degree p.H (S y))
    let B := rayAverage 46 x (fun y => value p.degree p.B (S y))
    let XH := rayAverage 46 x (fun y => √K*(x+y)*angularZ 46 x y*value p.degree p.H (S y))
    let XC := rayAverage 46 x (fun y => √K*(x+y)*angularZ 46 x y*value p.degree p.C (S y))
    φ.rayP (p.c 46) (value p.degree p.H) (value p.degree p.C) T x =
      tangentValue 46 (p.c 46) x - (φ.f T + (1-eps)) + (1-1/46)*XH +
        y₀*((1+amplitude K*m)*(c+φ.g T) + (1-1/46-m)*h) ∧
    φ.rayJ (value p.degree p.C) (value p.degree p.B) T x =
      y₀*(1-0.22*(1+amplitude K*m))*c + XC - B - (φ.j T + p.shift 46 K) := by
  intro φ y₀ m S c h B XH XC
  have hn : 3 < ((46:ℕ):ℝ) := by norm_num
  have hK : 0 < K := by linarith only [hr.bounds.2.1]
  obtain ⟨hl,hu⟩ := negative_ratio hn hx (by linarith)
  have hz := zero_lt_one.trans_le (hl.trans hu)
  let a := (-x)*√K
  let r := rayV 46 K T x
  let D : ℝ := 1-1/46
  have ha : 0 < a := mul_pos (by linarith) (by positivity)
  have hm : a*m = T := mul_div_cancel₀ _ ha.ne'
  have hray : r = -a*(1+amplitude K*m) := by
    unfold r
    rw [rayV_eq hK]
    unfold a at hm ⊢
    linear_combination amplitude K * hm
  let R (z : ℝ × ℝ) := T*z.1+√K*z.2/46
  let Z (q : ℕ → ℝ) (z : ℝ × ℝ) := z.1*value p.degree q (R z)
  let X (q : ℕ → ℝ) (z : ℝ × ℝ) := √K*(x*z.1+z.2)*value p.degree q (R z)
  let b (z : ℝ × ℝ) := value p.degree p.B (R z)
  have hR : Continuous R := by unfold R; fun_prop
  have hZ (q) : Continuous (Z q) := continuous_fst.mul ((value_continuous _ _).comp hR)
  have hX (q) : Continuous (X q) := by
    exact Continuous.mul (by fun_prop) ((value_continuous _ _).comp hR)
  have hb' : Continuous b := (value_continuous _ _).comp hR
  have eZ (q) : avg 46 x (Z q) = angularN 46 x/angularM 46 x *
      zMean 46 x (fun y => value p.degree q (S y)) := by
    rw [zMean,mul_div_cancel₀ _ hz.ne']
    simp only [avg,Exterior.Diagonal.bracket,Z,R,rayAverage,S,rayS,rayY,Nat.cast_ofNat,mul_assoc]
  have eX (q) : avg 46 x (X q) = rayAverage 46 x
      (fun y => √K*(x+y)*angularZ 46 x y*value p.degree q (S y)) := by
    simp only [avg,Exterior.Diagonal.bracket,X,R,rayAverage,S,rayS,rayY,Nat.cast_ofNat,mul_assoc,add_mul]
  have eB : avg 46 x b = B := by
    simp only [avg,Exterior.Diagonal.bracket,b,R,B,rayAverage,S,rayS,rayY,Nat.cast_ofNat,mul_assoc]
  have eF (v : ℝ) : avg 46 x (fun _ => v) = v := by
    rw [avg,Exterior.Diagonal.bracket,integral_const_mul]
    exact mul_div_cancel_right₀ _ (mass_pos_ray hn hx).ne'
  constructor
  · have ep : φ.rayP (p.c 46) (value p.degree p.H) (value p.degree p.C) T x =
        tangentValue 46 (p.c 46) x - avg 46 x (fun z =>
          (φ.f T + (1-eps)) + (-D)*X p.H z + r*Z p.C z +
          (T-D*a)*Z p.H z + (φ.g T*r)*z.1) := by
      unfold DiagonalFields.rayP rayAverage avg Exterior.Diagonal.bracket
      congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [X,Z,R,D,r,a,rayS,rayY,Nat.cast_ofNat,mul_assoc]
      ring
    rw [ep,avg_add hn hx (by fun_prop) continuous_fst,avg_add hn hx (by fun_prop) (hZ p.H),
      avg_add hn hx (by fun_prop) (hZ p.C),avg_add hn hx continuous_const (hX p.H),
      eF,eX,eZ,eZ,show avg 46 x Prod.fst = angularN 46 x/angularM 46 x from rfl,hray,
      show T-D*a = -a*(D-m) by linear_combination -hm]
    unfold y₀ exitScale a D XH c h
    ring
  have ej : φ.rayJ (value p.degree p.C) (value p.degree p.B) T x =
      avg 46 x (fun z => X p.C z + (-1)*b z + (a+theta*r)*Z p.C z +
        (-(φ.j T + p.shift 46 K))*1) := by
    unfold DiagonalFields.rayJ rayAverage avg Exterior.Diagonal.bracket
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [X,Z,R,b,r,a,rayS,rayY,Nat.cast_ofNat,mul_assoc]
    ring
  rw [ej,avg_add hn hx (by fun_prop) continuous_const,avg_add hn hx (by fun_prop) (hZ p.C),
    avg_add hn hx (hX p.C) hb',eX,eB,eZ,avg_one hn hx,hray]
  unfold y₀ exitScale a theta c XC
  ring

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46
