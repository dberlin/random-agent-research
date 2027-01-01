module

public import PromiseCodeFactor
public import Mathlib.Topology.Algebra.Polynomial

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical

/-- Choose hint accuracy before choosing the hint length or the field. -/
theorem precise_gate {a B r : ℕ} (hr : 0 < r) (p : 0 < B) (fit : 64*B ≤ a^2) :
    ∃ (R : ℝ[X]) (η : ℝ), 0 < η ∧ R.natDegree ≤ 2*(2*r)*a ∧
      ∀ t u : ℝ, 1/(B:ℝ) ≤ t → t ≤ 1 → |u-t| ≤ η → |t^(2*r) * R.eval u - 1| ≤ 1/6 := by
  obtain ⟨R,deg,ok⟩ := factor_gate (m:=2*r) (by positivity) p fit
  obtain ⟨δ,pos,near⟩ := Metric.uniformContinuousOn_iff_le.mp
    ((isCompact_Icc (a:=(-2:ℝ)) (b:=2)).uniformContinuousOn_of_continuous
      R.continuous.continuousOn) (1/24) (by norm_num)
  refine ⟨R,min δ 1,by positivity,deg,?_⟩
  intro t u lo hi close
  have l : 0 ≤ t := le_trans (by positivity) lo
  have h := abs_le.mp (close.trans (min_le_right _ _))
  have b := near u ⟨by linarith,by linarith⟩ t ⟨by linarith,by linarith⟩
    (by rw [Real.dist_eq]; exact close.trans (min_le_left _ _))
  rw [Real.dist_eq] at b
  apply (abs_sub_le _ (t^(2*r)*R.eval t) _).trans
  rw [← mul_sub,abs_mul,abs_of_nonneg (pow_nonneg l _)]
  have e := (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ l hi (n:=2*r))).trans b
  exact (add_le_add e (ok t lo hi)).trans (by norm_num)

/-- For a fixed finite hint range compactness provides the constant paid for
by the field size. No growth bound outside that range is assumed. -/
lemma finite_price (R : ℝ[X]) (T : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u : ℝ, |u| ≤ T → |R.eval u| ≤ K := by
  obtain ⟨K,h⟩ := (isCompact_Icc (a:=-T) (b:=T)).exists_bound_of_continuousOn R.continuous.continuousOn
  refine ⟨|K|,abs_nonneg _,fun u hu => ?_⟩
  simpa only [Real.norm_eq_abs] using (h u (abs_le.mp hu)).trans (le_abs_self K)

end PartialComposition.Unbounded.PromiseCode
