module

public import AngularRootHull
public import ExteriorConePair
import all ExteriorConePair
import all ExteriorConeIntegrate
import all AngularTangents

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior Exterior.Diagonal ConeTransfer
open Exterior.C16.Cone (capS capS_ray cap_average signed_lower negative_mass radicand_pos)

variable {K T x y : ℝ}

/-- Projection on the full parameter interval, independent of the exterior strips. -/
theorem rayS_mem (hK : K ∈ Icc (0:ℝ) 46) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band 46)
    (hf : T ≤ √K*x/46 + √((1-K/46)*(1-x^2/46))) (hy : 0 ≤ y) :
    rayS 46 K T x y ∈ Icc (0:ℝ) 1 := by
  have hx' : x^2 < (46:ℝ) := sub_pos.mp (SignedTangent.rad_pos (by norm_num) hx)
  have ha : 0 ≤ 1-K/46 := by linarith only [hK.2]
  have hb : 0 ≤ 1-x^2/46 := by linarith only [hx']
  have he : (√K*(x+y)/46 + √(1-K/46)*√(1-x^2/46))^2 +
      (√(1-K/46)*(x+y) - √K*√(1-x^2/46))^2/46 = 1+(2*x*y+y^2)/46 := by
    rw [add_sq,sub_sq]
    simp only [div_pow,mul_pow,sq_sqrt hK.1,sq_sqrt ha,sq_sqrt hb]
    ring
  rw [sqrt_mul ha] at hf
  have hp := radicand_pos (n := 46) (by simpa using hx') y
  rw [rayS,rayY,mul_div_right_comm,← add_mul,angularZ,← div_eq_mul_inv]
  refine ⟨div_nonneg (add_nonneg ht.1 (by positivity)) (sqrt_nonneg _),
    (div_le_one (sqrt_pos.mpr hp)).mpr ?_⟩
  push_cast
  refine (add_le_add_left hf _).trans ?_
  rw [show √K*x/46 + √(1-K/46)*√(1-x^2/46) + √K*y/46 =
    √K*(x+y)/46 + √(1-K/46)*√(1-x^2/46) by ring]
  exact le_sqrt_of_sq_le ((le_add_of_nonneg_right (by positivity)).trans_eq he)

/-- Signed first moment of a monotone field, with the derivative charged
only on the paired part of the negative ray. -/
theorem signed_column (hK : K ∈ Icc (0:ℝ) 46) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ 0)
    (hf : T ≤ √K*x/46 + √((1-K/46)*(1-x^2/46)))
    {a : ℕ → ℝ} {L U d : ℝ} (ha : ∀ u ∈ Icc (0:ℝ) 1, value 30 a u ∈ Icc L U)
    (hd : ∀ u ∈ Icc (0:ℝ) 1, deriv (value 30 a) u ∈ Icc 0 d) (hd₀ : 0 ≤ d) :
    rayAverage 46 x (fun y => √K*(x+y)*angularZ 46 x y*value 30 a (rayS 46 K T x y)) ∈
      Icc (L*√K*SignedTangent.H 46 x) (U*√K*SignedTangent.H 46 x+d*K/46) := by
  have hn : 3 < ((46:ℕ):ℝ) := by norm_num
  have hp : 0 < ((46:ℕ):ℝ) := by norm_num
  have hk := hK.1
  have hx' : x ∈ SignedTangent.band ((46:ℕ):ℝ) := by simpa using hx
  have hS : Continuous (capS 46 K T x) := by unfold capS SignedTangent.rad; fun_prop
  have hm : MapsTo (capS 46 K T x) (Icc x √((46:ℕ):ℝ)) (Icc 0 1) := by
    have h : MapsTo (capS 46 K T x) (Ioo x √((46:ℕ):ℝ)) (Icc 0 1) := by
      intro z hz
      rw [← (raySphere_image hp hx').1] at hz
      obtain ⟨y,hy,rfl⟩ := hz
      rw [capS_ray hp hx']
      exact rayS_mem hK ht hx hf (le_of_lt hy)
    simpa only [closure_Ioo hx'.2.ne,isClosed_Icc.closure_eq] using h.closure hS
  have he (z : ℝ) : capS 46 K T x z - capS 46 K T x (-z) = 2*√K*z/((46:ℕ):ℝ) := by
    simp only [capS,SignedTangent.rad,neg_sq]
    ring
  have hr := cap_average hn hx' (fun z => √K*z*value 30 a (capS 46 K T x z))
  have hz (y : ℝ) : raySphere 46 x y = (x+y)*angularZ 46 x y := by
    rw [raySphere,div_eq_mul_inv]; rfl
  simp only [↓capS_ray hp hx',hz,← mul_assoc] at hr
  rw [hr]
  have dh (u : ℝ) (_ : u ∈ Icc (0:ℝ) 1) : HasDerivAt (value 30 a) (deriv (value 30 a) u) u := by
    apply DifferentiableAt.hasDerivAt
    unfold value
    fun_prop
  constructor
  · have h := signed_lower hn hk hx' hx₀ hS hm he (fun u hu => (ha u hu).1)
      dh (fun u hu => (hd u hu).1) le_rfl
    simpa only [zero_mul,zero_div,add_zero,Nat.cast_ofNat] using h
  · have h := signed_lower (U := fun u => -value 30 a u) (U' := fun u => -deriv (value 30 a) u)
      (L := -U) (c := -d) hn hk hx' hx₀ hS hm he (fun u hu => neg_le_neg (ha u hu).2)
      (fun u hu => (dh u hu).neg) (fun u hu => neg_le_neg (hd u hu).2) (neg_nonpos.mpr hd₀)
    simpa only [mul_neg,neg_mul,neg_div,intervalIntegral.integral_neg,← neg_add,neg_le_neg_iff,
      Nat.cast_ofNat] using h

/-- Pair opposite abscissae on the negative tail, charging only the
unpaired mean and the second moment in the upper derivative estimate. -/
theorem paired (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band 46) (hx₀ : x ≤ -3.5)
    (hf : T ≤ √6.5*x/46 + √((1-6.5/46)*(1-x^2/46))) :
    0 ≤ rayAverage 46 x (fun y => √6.5*(x+y)*angularZ 46 x y*value 30 proposal.H (rayS 46 6.5 T x y)) ∧
    rayAverage 46 x (fun y => √6.5*(x+y)*angularZ 46 x y*value 30 proposal.C (rayS 46 6.5 T x y)) ∈
      Icc (-0.041:ℝ) 1.64 := by
  have hx' : x ≤ 0 := by linarith
  have hk : (6.5:ℝ) ∈ Icc (0:ℝ) 46 := by norm_num
  have hh := signed_column hk ht hx hx' hf (fun u hu => (field_bounds hu).1) (d := 16.629)
    (fun u hu => ⟨by linarith only [(field_bounds hu).2.2.2.1.1],(field_bounds hu).2.2.2.1.2⟩) (by norm_num)
  have hc := signed_column hk ht hx hx' hf (fun u hu => (field_bounds hu).2.1) (d := 9.823)
    (fun u hu => ⟨by linarith only [(field_bounds hu).2.2.2.2.1],(field_bounds hu).2.2.2.2.2⟩) (by norm_num)
  obtain ⟨_,hp,hm⟩ := negative_mass (n := 46) (by norm_num) (x := x) (by simpa using hx) (by linarith)
  push_cast at hp hm
  have hr : √6.5 ≤ 2.55 := sqrt_le_iff.mpr (by norm_num)
  have h := mul_le_mul hr hm hp.le (by norm_num)
  exact ⟨le_trans (by positivity) hh.1,le_trans (by linarith only [h]) hc.1,
    hc.2.trans (by linarith only [h])⟩

end SphericalCovering.AngularLoss.AngularRoot.Cell
