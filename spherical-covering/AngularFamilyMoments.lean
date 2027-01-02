module

public import AngularFamilyBall
public import AngularRootColumn

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Moments
open ChartGaussian.Moments.Mass.Taylor Exterior Exterior.C14 Expansion
open Dot (Ball Samples)

/-! At radius zero the constant and linear coefficients require just two
Wallis integrals. Advance the two parities by rational factors, with no
square root or field normalization in the recurrence. -/

def evenMass : ℚ :=
  5813562838255059717360416453238643460170449784768314633244003730786703683656155801003318819304066094923107803480021526228865719783105205949966375767701873795308734981851051959245303917746699748 / 2^640
def oddMass : ℚ :=
  5749330486696082745386227144032406492683355207941748002007660548590973377532320456474652403734551867672963505615321712783335254584247211586713276111968022869044787122369571623794745121183931186 / 2^640

private theorem seeds640 : Seeds 46 evenMass oddMass (1/2^640) :=
  ⟨seed_bound (k := 44) (by decide) rfl (by decide +kernel),
   seed_bound (k := 45) (by decide) rfl (by decide +kernel)⟩

def startAt (d j l : ℕ) : JetBall :=
  let a := coefficient (invDim 46) d j l
  enclose (a.center evenMass oddMass) (a.error (1/2^640))

theorem startAt_has (d j l : ℕ) : (startAt d j l).Has (coef 46 (d+j) j l) := by
  rw [← coefficient_eval (by norm_num : 3 < ((46:ℕ):ℝ))]
  exact enclose_at (seeds640.affine _)

def advance (d j l : ℕ) (x : JetBall) :=
  (x.times ((45+d+l)*(j+l+1))).byNat (46*(l+1)*(l+2))

def seriesAt (d j : ℕ) (x y : JetBall) : ℕ → JetBall
  | 0 => x
  | 1 => y
  | l+2 => advance d j l (seriesAt d j x y l)

private lemma seriesAt_has {d j : ℕ} {p : Column} {x y : JetBall} (h : Steps d j p)
    (h₀ : x.Has (p 0)) (h₁ : y.Has (p 1)) (l : ℕ) : (seriesAt d j x y l).Has (p l) := by
  induction l using Nat.twoStepInduction with
  | zero => exact h₀
  | one => exact h₁
  | more l ih _ =>
    rw [seriesAt,h]
    have e : (ratio (invDim 46) d j l:ℝ)*p l =
        p l * (((45+d+l)*(j+l+1):ℕ):ℝ) / ((46*(l+1)*(l+2):ℕ):ℝ) := by
      unfold ratio invDim
      push_cast
      field_simp
      ring
    rw [e]
    exact (ih.times _).byNat (by positivity)

def momentAt (m j : ℕ) : ℕ → JetBall :=
  let d := m-j
  seriesAt d j (startAt d j 0) (startAt d j 1)

theorem momentAt_has {m j : ℕ} (hj : j ≤ m) (l : ℕ) : (momentAt m j l).Has (coef 46 m j l) := by
  have h := seriesAt_has (moment_steps (m-j) j) (startAt_has _ _ 0) (startAt_has _ _ 1) l
  rw [Nat.sub_add_cancel hj] at h
  exact h

def guideAt : ℕ → JetBall := seriesAt 0 0 JetBall.one JetBall.zero

theorem guideAt_has (l : ℕ) : (guideAt l).Has (C16.Gcoef (invDim 46) l:ℝ) := by
  apply seriesAt_has guide_steps
  · simpa only [C16.Gcoef,Rat.cast_one] using JetBall.has_one
  · simpa only [C16.Gcoef,Rat.cast_zero] using JetBall.has_zero

/-- Quantize only after the last recurrence step; integer rounding is
then charged once at the precision of the requested comparison row. -/
def quantize (b : ℕ) (x : JetBall) : Ball :=
  let v := x.byNat (2^(2304-b))
  ⟨v.mid,v.err⟩

theorem quantize_has {b : ℕ} (hb : b ≤ 2304) {x : JetBall} {v : ℝ} (h : x.Has v) :
    (quantize b x).Has b v := by
  have hd := h.byNat (show 0 < (2:ℕ)^(2304-b) by positivity)
  have e : (JetBall.scale:ℝ) * (v/((2^(2304-b):ℕ):ℝ)) = 2^b*v := by
    rw [JetBall.scale,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
      show (2:ℝ)^2304 = 2^b * 2^(2304-b) by rw [← pow_add,Nat.add_sub_of_le hb]]
    field_simp
  rw [JetBall.Has,e] at hd
  exact hd

def samples (b : ℕ) : Samples :=
  ⟨fun i => quantize b ((guideAt (i+1)).times (i+1)),
   fun m j l => quantize b (momentAt m j l),
   fun m j l => quantize b ((momentAt m j (l+1)).times (l+1))⟩

theorem valid {b : ℕ} (hb : b ≤ 2304) (i : ℕ) : (samples b).Valid b i := by
  constructor
  · intro hi
    rw [Radial.G,ite_eq_left hi,mul_comm]
    simpa only [samples,Nat.cast_add,Nat.cast_one] using quantize_has hb ((guideAt_has (i+1)).times (i+1))
  · intro m _ j hj l _ _ hl
    rw [Radial.M,ite_eq_left hl]
    exact quantize_has hb (momentAt_has hj l)
  intro m _ j hj l _ _ hl
  rw [Radial.X,ite_eq_left hl,mul_comm]
  simpa only [samples,Nat.cast_add,Nat.cast_one] using quantize_has hb ((momentAt_has hj (l+1)).times (l+1))

end SphericalCovering.AngularLoss.AngularRoot.Cell.Family46.Moments
