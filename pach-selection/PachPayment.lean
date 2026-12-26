module

public import PachCofactor
public import PachJacobian

/-! Determinant-weighted light events, with the other shifts held fixed. -/

@[expose] public section

namespace PachSelection

open Finset MeasureTheory Module

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*}
  [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Coordinates used by a whole fiber of possible replacements. The sampled
index does not enter the choice of chart. -/
structure FiberChart (A E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  B : E →ₗ[ℝ] E
  inj : Function.Injective B
  w : A → E
  sgn : A → Bool

namespace FiberChart

variable {A : Type*}

noncomputable def height (C : FiberChart A E) (x : A) : ℝ :=
  Real.sqrt (1 + ‖C.B (C.w x)‖ ^ 2)

noncomputable def light [Fintype A] (C : FiberChart A E) (K H : Set E) (p : A → ℝ)
    (α η : ℝ) (x : A) : ℝ :=
  (ProbabilityTheory.cond volume K).real
    (shiftLightEvent univ C.sgn C.height C.w H (fun _ => {z | ‖C.B z‖ ≤ η}) p α x)

end FiberChart

/-- The §4.3 joint estimate. The row-chart determinant identity is the
geometric input; no conditional probability bound is assumed. -/
theorem balancedFrame_light_payment
    (X : ∀ i, κ i → ι → ℝ) (p q : ∀ i, κ i → ℝ) (i : ι)
    (hq : q ∈ frameLaws κ) (hp : ∀ j, 0 ≤ p i j)
    (hbal : ∀ j, q i j * √(replacementMoment q X i j) ≤ p i j * √(∑ J, frameWeight q X J))
    (C : (∀ l, κ l) → FiberChart (κ i) E)
    (hC : ∀ J j, C (Function.update J i j) = C J)
    (hd : ∀ J : ∀ l, κ l, |(Matrix.of fun l => X l (J l)).det| =
      |(C J).B.det| / (C J).height (J i))
    {K H : Set E} (hK : MeasurableSet K) (hV : 0 < volume.real K)
    (hH : MeasurableSet H) (hHK : H ⊆ K) {α η : ℝ} (hα : 0 < α) (hη : 0 ≤ η) :
    (∑ J, frameWeight q X J * (C J).light K H (p i) α η (J i)) ≤
      √((∑ J, frameWeight q X J) * Fintype.card ι) *
        (α * (1 + η) ^ (finrank ℝ E + 1) * ((finrank ℝ E : ℝ) + 1) *
          volume.real (Metric.closedBall (0 : WithLp 2 (E × ℝ)) 1) / volume.real K) := by
  refine balanced_frame_payment_average X i hq hbal
    (fun J => (C J).light K H (p i) α η (J i)) (fun _ => measureReal_nonneg) ?_ ?_
  · exact div_nonneg (mul_nonneg (by positivity) measureReal_nonneg) hV.le
  intro J
  simp only [hd, hC, Function.update_self]
  exact shiftLightEvent_prob_sum_le_euclidean (rows := univ) (sgn := (C J).sgn)
    (w := (C J).w) (u := (C J).height) (C J).B (C J).inj (fun _ _ => rfl)
    (fun j _ => hp j) hα hη hK hV hH hHK

end PachSelection

end
