module

public import ExteriorConePair
public import ExteriorConeNegative
public import ExteriorConeRight

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set ConeTransfer
open scoped Classical

/-- Allow sharper coefficient bounds on each radius and reciprocal-dimension
box. The derivative tests are needed only on the polynomial argument. -/
structure Envelope (s : Strip) (φ : Fields) (Bm Bp Cm Cp Cd : ℝ) : Prop where
  b : ∀ u ∈ Icc (0:ℝ) 1, φ.b u ∈ Icc Bm Bp
  c : ∀ u ∈ Icc (0:ℝ) 1, φ.C u ∈ Icc Cm Cp
  signs : Cm ≤ 0 ∧ 0 ≤ Cp ∧ 0 ≤ Cd
  first : s = .first → ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ φ.C u
  h : ∀ u ∈ Icc (0:ℝ) 1, φ.H u ∈ Icc (-(rightRow s).hNeg) (rightRow s).hMax
  h' : ∃ D : ℝ, 0 ≤ D ∧ ∀ u ∈ Icc (0:ℝ) 1, ∃ a ∈ Icc (if s = .first then -0.002 else 0) D,
    HasDerivAt φ.H a u
  c' : ∀ u ∈ Icc (0:ℝ) 1, ∃ a ∈ Icc (if s = .first then -0.002 else 0) Cd, HasDerivAt φ.C a u

variable {s : Strip} {n : ℕ} {K T x Bm Bp Cm Cp Cd : ℝ} {φ : Fields}

theorem Envelope.paired (e : Envelope s φ Bm Bp Cm Cp Cd) (hs : s.Covers n K)
    (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ SignedTangent.band n) (hx₀ : x ≤ -2)
    (hf : T ≤ √K*x/n + √((1-K/n)*(1-x^2/n))) :
    (if s = .first then -0.001*√K else 0) ≤ (1-1/(n:ℝ))*rayAverage n x
      (fun y => √K*(x+y)*angularZ n x y*φ.H (rayS n K T x y)) ∧
    rayAverage n x (fun y => √K*(x+y)*angularZ n x y*φ.C (rayS n K T x y)) ∈
      Icc (if s = .first then -0.001 else 0.09*√K*Cm) (0.09*√K*Cp + K/n*Cd) := by
  let a : ℝ := if s = .first then -0.002 else 0
  have ha : a ≤ 0 := by unfold a; split <;> norm_num
  have hD {U : ℝ → ℝ} {D : ℝ}
      (hd : ∀ u ∈ Icc (0:ℝ) 1, ∃ b ∈ Icc a D, HasDerivAt U b u) :
      (∀ u ∈ Icc (0:ℝ) 1, HasDerivAt U (deriv U u) u) ∧
        ∀ u ∈ Icc (0:ℝ) 1, deriv U u ∈ Icc a D := by
    constructor <;> intro u hu <;> obtain ⟨b,hb,h⟩ := hd u hu <;> rw [h.deriv]
    · exact h
    · exact hb
  obtain ⟨D,hD₀,h'⟩ := e.h'
  obtain ⟨dh,hh⟩ := hD h'
  obtain ⟨dc,hc⟩ := hD e.c'
  have hn : 0 < (n:ℝ) := by linarith [hs.1]
  have hk := zero_lt_one.trans hs.2.1
  have hm := (negative_mass hs.1 hx hx₀).2.2
  have h₀ : x ≤ 0 := by linarith
  have hH := (negative_pair hs hT hx h₀ hf e.h dh hh ha hD₀).1
  have hC := negative_pair hs hT hx h₀ hf e.c dc hc ha e.signs.2.2
  have hL : 0 ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((div_le_one hn).mpr (by linarith [hs.1]))
  have hR := sqrt_nonneg K
  have hB : K ≤ 9 := hs.2.2.2.trans (by cases s <;> norm_num [Strip.b])
  have h3 : √K ≤ 3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  refine ⟨?_,?_,?_⟩
  · apply le_trans _ (mul_le_mul_of_nonneg_left hH hL)
    by_cases he : s = .first
    · have hd : -0.0002*√K ≤ -0.002*K/n := by
        rw [le_div_iff₀ hn]
        nlinarith only [mul_le_mul_of_nonneg_left hs.1 hR,mul_le_mul_of_nonneg_left h3 hR,
          Real.sq_sqrt hk.le,hR]
      have hm' := mul_le_mul_of_nonneg_left hm hR
      simp only [a,he,rightRow,↓reduceIte]
      apply le_trans _ (mul_le_mul_of_nonneg_left (show -0.001*√K ≤
        -0.001*√K*SignedTangent.H n x + -0.002*K/n by linarith only [hd,hm',hR]) hL)
      nlinarith only [mul_nonneg (by positivity : 0 ≤ 1/(n:ℝ)) hR]
    · have hr : (rightRow s).hNeg = 0 := by cases s <;> first | rfl | contradiction
      simp [a,he,hr]
  · by_cases he : s = .first
    · have hU : ∀ u ∈ Icc (0:ℝ) 1, φ.C u ∈ Icc 0 Cp := fun u hu => ⟨e.first he u hu,(e.c u hu).2⟩
      apply le_trans _ (negative_pair hs hT hx h₀ hf hU dc hc ha e.signs.2.2).1
      simp [a,he]
      rw [le_div_iff₀ hn]
      linarith only [hB,hs.1]
    · apply le_trans _ hC.1
      simp [a,he]
      linarith only [mul_le_mul_of_nonpos_left hm (mul_nonpos_of_nonpos_of_nonneg e.signs.1 hR)]
  · apply le_trans hC.2
    linarith only [mul_le_mul_of_nonneg_left hm (mul_nonneg e.signs.2.1 hR),
      show Cd*K/n = K/n*Cd by ring]

end SphericalCovering.AngularLoss.Exterior.C16.Cone
