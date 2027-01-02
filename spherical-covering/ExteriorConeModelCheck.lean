module

public import ExteriorConeAssembly
public import ExteriorConeModelSums
public import ExteriorConeModelShifts
public import ExteriorConeModelExact

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.Exterior.C16.Cone
open Real Set

namespace Model

/-- Only the model is evaluated in this check. The allowances include the
whole recurrence error, not just the error in the three seeds. -/
def Safe (s : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) :=
  Feasible s (v.price s n K T a x - v.loss s n K T a x - 0.0021)
    (v.weight s n K a x - 0.0001) (|v.velocity K a x|+0.0001)
    (|v.aux s n K a x| + v.charge s K a x + 0.0021)

variable {s : Strip} {n : ℕ} {K T a x : ℝ} {u v : Model}

theorem Safe.transfer (hv : v.Safe s n K T a x) (h : Close s u v)
    (hs : s.Covers n K) (hT : T ∈ Icc (0:ℝ) 1) (ha : |a| ≤ 3.25) (hx : |x| ≤ 3.25) :
    Feasible s (u.price s n K T a x - u.loss s n K T a x) (u.weight s n K a x)
      |u.velocity K a x| (|u.aux s n K a x| + u.charge s K a x) := by
  obtain ⟨hp,hj⟩ := h.sums hs hT ha hx
  obtain ⟨hl,hc,hr,hw⟩ := h.shifts hs hT ha hx
  refine Feasible.widen hv ?_ ?_ ?_ ?_
  · linarith only [(abs_le.mp hp).1,(abs_le.mp hl).2]
  · linarith only [(abs_le.mp hw).1]
  · rw [abs_abs]
    linarith only [abs_sub_abs_le_abs_sub (u.velocity K a x) (v.velocity K a x),hr]
  · have h₀ : 0 ≤ u.charge s K a x := by
      have hm : 0 ≤ (Left.dcShift s:ℝ) := by cases s <;> norm_num [Left.dcShift]
      unfold charge
      positivity
    rw [abs_of_nonneg (add_nonneg (abs_nonneg _) h₀)]
    linarith only [(abs_le.mp hc).2,abs_sub_abs_le_abs_sub (u.aux s n K a x) (v.aux s n K a x),hj]

structure Valid (s : Strip) (n : ℕ) (K T a x : ℝ) (v : Model) : Prop where
  residual : Hermite.Residual (degree s) n K T a x v.p v.q v.y
  guide : (hermite a x (angularG₀ n) - v.g).norm ≤ 1/10^14
  safe : Safe s n K T a x v

theorem Valid.check (h : v.Valid s n K T (axis n K T) x) (hs : s.Covers n K)
    (hT : T ∈ Icc (0:ℝ) 1) (hx : x ∈ Icc (-2.25:ℝ) 3.25) (hne : x ≠ axis n K T) :
    Budget.Check s n K T x := by
  have hd := Hermite.domain_of_covers hs hT hx
  have hc := close_of_residual hs hT hx hne h.residual h.guide
  exact (exact_check hs hT hne).mpr (h.safe.transfer hc hs hT hd.center hd.arg)

end Model

/-- Either closed half can cover zero. The overlap is deliberate. -/
def Half (s : Strip) (n : ℕ) (K : ℝ) (positive : Bool) : Prop :=
  ∀ T ∈ Icc (0:ℝ) 1, ∀ x ∈ (if positive then Icc 0 (rightCut s) else Icc (left s) 0),
    x ≠ axis n K T → ∃ v : Model, v.Valid s n K T (axis n K T) x

theorem compact_of_halves {s : Strip} {n : ℕ} {K : ℝ} (hs : s.Covers n K)
    (neg : Half s n K false) (pos : Half s n K true) : Compact s n K := by
  intro T hT x hx hne
  have h : ∃ v : Model, v.Valid s n K T (axis n K T) x := by
    rcases le_total x 0 with h|h
    · exact neg T hT x ⟨hx.1,h⟩ hne
    · exact pos T hT x ⟨h,hx.2⟩ hne
  obtain ⟨v,hv⟩ := h
  exact hv.check hs hT (middle_domain hx) hne

end SphericalCovering.AngularLoss.Exterior.C16.Cone
