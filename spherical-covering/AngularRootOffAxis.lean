module

public import AngularRootExpandFit

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.OffAxis
open Real Set Exterior Exterior.Diagonal Exterior.C14 Exterior.C16.Cone AngularBands.Polynomial

/-- Keep the vanishing linear factor outside the truncated C expansion. -/
def U (T x : ℝ) :=
  proposal.L*C16.Gseries 46 1122 x - (T*expandPoly 46 6.5 T x 30 proposal.H 1 0 -
    (1-1/((46:ℕ):ℝ))*√6.5*expandPoly 46 6.5 T x 30 proposal.H 0 1) -
    √6.5*((x-axis 46 6.5 T)*expandPoly 46 6.5 T x 30 proposal.C 1 0) - series 46 0 0 1122 x

def V (T x : ℝ) :=
  √6.5*expandPoly 46 6.5 T x 30 proposal.C 0 1 - expandPoly 46 6.5 T x 30 proposal.B 0 0 +
    (theta*√6.5)*((x-axis 46 6.5 T)*expandPoly 46 6.5 T x 30 proposal.C 1 0)

variable {T x : ℝ}

/-- The error is measured in the actual divided values, not in the raw
numerator before division by a possibly arbitrarily small displacement. -/
theorem finite (ht : T ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (-3.5:ℝ) 3.5)
    (hne : x ≠ axis 46 6.5 T) :
    Fit (axis 46 6.5 T) x (proposal.U 46 6.5 T) (U T) (1/10^47) ∧
    Fit (axis 46 6.5 T) x (proposal.V 46 6.5 T) (V T) (1/10^47) := by
  have hr := axis_middle ht
  have hs : |x-axis 46 6.5 T| ≤ 7 := abs_le.mpr (by constructor <;> linarith [hr.1,hr.2,hx.1,hx.2])
  have hG : Fit (axis 46 6.5 T) x (angularG₀ 46) (C16.Gseries 46 1122) (1/10^100) :=
    guide_divided hx hr hne
  have hM : Fit (axis 46 6.5 T) x (angularM 46) (series 46 0 0 1122) (1/10^100) := by
    rw [show angularM 46 = fun y => moment 46 y 0 0 by funext y; exact (base _ _).symm]
    exact middle_divided (by decide) (by decide) hr hx hne
  have hH := expansion_fit (a := 1) (b := 0) hr hx hne ht proposal.H small.H (by decide)
  have hH' := expansion_fit (a := 0) (b := 1) hr hx hne ht proposal.H small.H (by decide)
  have hC := (expansion_fit (a := 1) (b := 0) hr hx hne ht proposal.C small.C (by decide)).shift hs
  have hC' := expansion_fit (a := 0) (b := 1) hr hx hne ht proposal.C small.C (by decide)
  have hB := expansion_fit (a := 0) (b := 0) hr hx hne ht proposal.B small.B (by decide)
  have hp : √6.5 ≤ 3 := sqrt_le_iff.mpr (by norm_num)
  have hg := small.scale
  constructor
  · have he : proposal.U 46 6.5 T = fun y => proposal.L*angularG₀ 46 y -
        (T*expansion 46 6.5 T y 30 proposal.H 1 0 - (1-1/((46:ℕ):ℝ))*√6.5*expansion 46 6.5 T y 30 proposal.H 0 1) -
        √6.5*((y-axis 46 6.5 T)*expansion 46 6.5 T y 30 proposal.C 1 0) - angularM 46 y := by
      funext y
      rw [AngularBands.Data.U,numerator,Diagonal.correction,show proposal.degree = 30 by rfl]
      have hvel : √6.5*(y-axis 46 6.5 T) = √6.5*y-((46:ℕ):ℝ)*regularA 46 6.5*T := by
        rw [axis,mul_sub,← mul_assoc,mul_div_cancel₀ _ (by positivity : √6.5 ≠ 0)]
        norm_num
      rw [← mul_assoc (√6.5) (y-axis 46 6.5 T),hvel]
      simp
    rw [he]
    have q := (hH.scale hne T).sub (hH'.scale hne ((1-1/((46:ℕ):ℝ))*√6.5)) hne
    apply ((((hG.scale hne proposal.L).sub q hne).sub (hC.scale hne √6.5) hne).sub hM hne).mono
    rw [abs_of_nonneg ht.1,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    norm_num at hp ⊢
    linarith only [hp,hg,ht.2]
  · have he : proposal.V 46 6.5 T = fun y =>
        √6.5*expansion 46 6.5 T y 30 proposal.C 0 1 - expansion 46 6.5 T y 30 proposal.B 0 0 +
        (theta*√6.5)*((y-axis 46 6.5 T)*expansion 46 6.5 T y 30 proposal.C 1 0) := by
      funext y
      rw [AngularBands.Data.V,third,show proposal.degree = 30 by rfl,rayV,axis]
      ring
    rw [he]
    apply (((hC'.scale hne √6.5).sub hB hne).add_scale hC hne (theta*√6.5)).mono
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    norm_num [theta] at hp ⊢
    linarith only [hp]

end SphericalCovering.AngularLoss.AngularRoot.Cell.OffAxis
