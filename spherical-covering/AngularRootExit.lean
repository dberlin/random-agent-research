module

public import AngularBandRays
public import AngularRootHull
public import ExteriorConeWeight
public import ExteriorConeConvex
import all ExteriorConeCurvature

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set MeasureTheory Exterior.Diagonal Exterior.C16.Cone ConeTransfer

variable {T x : ℝ}

set_option maxHeartbeats 1200000 in
/-- Separate the tilted means from the two mixed averages. The shift in the
auxiliary field is restored before averaging, just as in `rayJ`. -/
theorem exit_rays (hr : Band.initial.Covers ((46:ℕ):ℝ) 6.5) (hb : proposal.Budgets 46 6.5)
    (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5) :
    let φ := proposal.fields hr hb
    let y₀ := exitScale 46 6.5 x
    let m := T/((-x)*√6.5)
    let S := rayS 46 6.5 T x
    let c := zMean 46 x (fun y => value 30 proposal.C (S y))
    let h := zMean 46 x (fun y => value 30 proposal.H (S y))
    let B := rayAverage 46 x (fun y => value 30 proposal.B (S y))
    let XH := rayAverage 46 x (fun y => √6.5*(x+y)*angularZ 46 x y*value 30 proposal.H (S y))
    let XC := rayAverage 46 x (fun y => √6.5*(x+y)*angularZ 46 x y*value 30 proposal.C (S y))
    φ.rayP (proposal.c 46) (value proposal.degree proposal.H) (value proposal.degree proposal.C) T x =
      tangentValue 46 (proposal.c 46) x - (φ.f T + (1-eps)) + (1-1/46)*XH +
        y₀*((1+(253/45)*m)*(c+φ.g T) + (1-1/46-m)*h) ∧
    φ.rayJ (value proposal.degree proposal.C) (value proposal.degree proposal.B) T x =
      y₀*(1-0.22*(1+(253/45)*m))*c + XC - B - (φ.j T + proposal.shift 46 6.5) := by
  intro φ y₀ m S c h B XH XC
  have hn : 3 < ((46:ℕ):ℝ) := by norm_num
  obtain ⟨hl,hu⟩ := negative_ratio hn hx (by linarith)
  have hz := zero_lt_one.trans_le (hl.trans hu)
  let a := (-x)*√6.5
  let r := rayV 46 6.5 T x
  let D : ℝ := 1-1/46
  have ha : 0 < a := mul_pos (by linarith) (by positivity)
  have hm : a*m = T := mul_div_cancel₀ _ ha.ne'
  have hray : r = -a*(1+(253/45)*m) := by
    unfold r
    rw [rayV,mul_sub,← mul_assoc,mul_div_cancel₀ _ (by positivity : √6.5 ≠ 0)]
    rw [show ((46:ℕ):ℝ)*regularA ((46:ℕ):ℝ) 6.5 = 253/45 by norm_num [regularA]]
    unfold a at hm ⊢
    linear_combination (253/45)*hm
  let R (z : ℝ × ℝ) := T*z.1+√6.5*z.2/46
  let Z (p : ℕ → ℝ) (z : ℝ × ℝ) := z.1*value 30 p (R z)
  let X (p : ℕ → ℝ) (z : ℝ × ℝ) := √6.5*(x*z.1+z.2)*value 30 p (R z)
  let b (z : ℝ × ℝ) := value 30 proposal.B (R z)
  have hR : Continuous R := by unfold R; fun_prop
  have hZ (p) : Continuous (Z p) := continuous_fst.mul ((value_continuous _ _).comp hR)
  have hX (p) : Continuous (X p) := by
    exact Continuous.mul (by fun_prop) ((value_continuous _ _).comp hR)
  have hb' : Continuous b := (value_continuous _ _).comp hR
  have eZ (p) : avg 46 x (Z p) = angularN 46 x/angularM 46 x *
      zMean 46 x (fun y => value 30 p (S y)) := by
    rw [zMean,mul_div_cancel₀ _ hz.ne']
    simp only [avg,Exterior.Diagonal.bracket,Z,R,rayAverage,S,rayS,rayY,Nat.cast_ofNat,mul_assoc]
  have eX (p) : avg 46 x (X p) = rayAverage 46 x
      (fun y => √6.5*(x+y)*angularZ 46 x y*value 30 p (S y)) := by
    simp only [avg,Exterior.Diagonal.bracket,X,R,rayAverage,S,rayS,rayY,Nat.cast_ofNat,mul_assoc,add_mul]
  have eB : avg 46 x b = B := by
    simp only [avg,Exterior.Diagonal.bracket,b,R,B,rayAverage,S,rayS,rayY,Nat.cast_ofNat,mul_assoc]
  have eF (v : ℝ) : avg 46 x (fun _ => v) = v := by
    rw [avg,Exterior.Diagonal.bracket,integral_const_mul]
    exact mul_div_cancel_right₀ _ (mass_pos_ray hn hx).ne'
  rw [show proposal.degree = 30 by rfl]
  constructor
  · have ep : φ.rayP (proposal.c 46) (value 30 proposal.H) (value 30 proposal.C) T x =
        tangentValue 46 (proposal.c 46) x - avg 46 x (fun z =>
          (φ.f T + (1-eps)) + (-D)*X proposal.H z + r*Z proposal.C z +
          (T-D*a)*Z proposal.H z + (φ.g T*r)*z.1) := by
      unfold DiagonalFields.rayP rayAverage avg Exterior.Diagonal.bracket
      congr 2
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      simp only [X,Z,R,D,r,a,rayS,rayY,Nat.cast_ofNat,mul_assoc]
      ring
    rw [ep,avg_add hn hx (by fun_prop) continuous_fst,avg_add hn hx (by fun_prop) (hZ proposal.H),
      avg_add hn hx (by fun_prop) (hZ proposal.C),avg_add hn hx continuous_const (hX proposal.H),
      eF,eX,eZ,eZ,show avg 46 x Prod.fst = angularN 46 x/angularM 46 x from rfl,hray,
      show T-D*a = -a*(D-m) by linear_combination -hm]
    unfold y₀ exitScale a D XH c h
    ring
  have ej : φ.rayJ (value 30 proposal.C) (value 30 proposal.B) T x =
      avg 46 x (fun z => X proposal.C z + (-1)*b z + (a+theta*r)*Z proposal.C z +
        (-(φ.j T + proposal.shift 46 6.5))*1) := by
    unfold DiagonalFields.rayJ rayAverage avg Exterior.Diagonal.bracket
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [X,Z,R,b,r,a,rayS,rayY,Nat.cast_ofNat,mul_assoc]
    ring
  rw [ej,avg_add hn hx (by fun_prop) continuous_const,avg_add hn hx (by fun_prop) (hZ proposal.C),
    avg_add hn hx (hX proposal.C) hb',eX,eB,eZ,avg_one hn hx,hray]
  unfold y₀ exitScale a theta c XC
  ring

end SphericalCovering.AngularLoss.AngularRoot.Cell
