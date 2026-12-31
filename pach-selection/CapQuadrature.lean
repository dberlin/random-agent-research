module

public import CapCells

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Metric Finset
variable {k n : ℕ} {α : Type} [Fintype α]
local notation "E" => PachPoint k

/-- The allocation only dominates the true mass in one direction.
    Consequently it is applied to the *loss* of each directional test.
    There is one error allowance per sample, not per cell. -/
theorem quadrature (μ : Measure E) [IsProbabilityMeasure μ] (P : Partition k α)
    (A : Allocation (P.weight μ) n) {K : Set E} (hK : μ Kᶜ = 0)
    (x : Fin n → E)
    (f : E → ℝ) (hi : Integrable f μ) (hn : ∀ y, 0 ≤ f y) (err : ℝ)
    (ho : ∀ i y, y ∈ K → P.tag y = A.cell i → f (x i) - err ≤ f y) :
    (∑ i, f (x i)) ≤ ((n:ℝ)+Fintype.card α)*(∫ y, f y ∂μ) + n*err := by
  let g := fun a => (∫ y in P.piece a, f y ∂μ) / P.weight μ a
  have g₀ (a) : 0 ≤ g a := div_nonneg (integral_nonneg hn) measureReal_nonneg
  have bound (i : Fin n) : f (x i) ≤ g (A.cell i) + err := by
    unfold g
    rw [← sub_le_iff_le_add,le_div_iff₀ (A.pos i)]
    let B := P.piece (A.cell i)
    have h : ∀ᵐ y ∂μ.restrict B, f (x i) - err ≤ f y := by
      filter_upwards [ae_restrict_of_ae (ae_iff.mpr hK : ∀ᵐ y ∂μ, y ∈ K),
        ae_restrict_mem (P.measurable (A.cell i))] with y hy hb
      exact ho i y hy hb
    have he := integral_mono_ae (integrable_const (f (x i) - err)) (hi.restrict (s:=B)) h
    rw [setIntegral_const,smul_eq_mul,mul_comm] at he
    exact he
  have total : ∑ a, P.weight μ a*g a ≤ ∫ y, f y ∂μ := by
    rw [← P.integral μ hi]
    refine sum_le_sum fun a _ => ?_
    by_cases h : P.weight μ a = 0
    · rw [h,zero_mul]; exact integral_nonneg hn
    · unfold g
      rw [mul_comm,div_mul_cancel₀ _ h]
  have base := (A.charge g g₀).trans (mul_le_mul_of_nonneg_left total (by positivity))
  refine (sum_le_sum (s:=univ) fun i _ => bound i).trans ?_
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact add_le_add_left base _

end PachSelection.LiftBound.Cap
