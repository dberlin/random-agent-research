module

public import PowerPathCoordinate
public import PowerPathMember

/-! From the averaged rate to one actual member with both bounds. -/
@[expose] public section
noncomputable section
namespace SliceCore.TensorTransport.Power
open Finset Filter Topology

variable {ι R : Type*} {X : ι → Type*} [Fintype ι] [∀ i, Fintype (X i)]
variable [Fintype R] [Nonempty R] {s M : ℝ} {ρ : ι → ℝ}

theorem member_loss (hs : 1 < s) (hs' : s ≤ 2) (hr : ∀ i, 0 < ρ i)
    (w v : R → ∀ i, X i → ℝ) (h : R → ℝ)
    (hw : ∀ r i j, 0 ≤ w r i j) (hv : ∀ r i j, 0 ≤ v r i j)
    (base : ∀ r, pathEnergy s ρ (w r) = M)
    (affected : ∀ r, pathEnergy s ρ (v r) < M → 0 < h r ∧
      ∃ e : ∀ i, X i, 1 ≤ ∑ i, w r i (e i) ∧ ∑ i, v r i (e i) ≤ 1-h r)
    (lower : ∀ᶠ t in 𝓝[>] (0 : ℝ), M*(1-t/(Fintype.card R : ℝ))^s ≤
      (∑ r, pathEnergy s ρ (memberPath s ρ (w r) (v r) (h r) t))/(Fintype.card R : ℝ)) :
    let p := M/(Fintype.card R : ℝ)
    ∃ r, M-pathEnergy s ρ (v r) ≤ min p (lossScale s ρ*p^2) := by
  let p := M/(Fintype.card R : ℝ)
  let Δ := fun r => M-pathEnergy s ρ (v r)
  let g := fun r => max (Δ r) (Real.sqrt (Δ r/lossScale s ρ))
  have total : ∑ r, g r ≤ M := member_sum hs hs' hr w v h hw hv base affected lower
  have avg : ∃ r, g r ≤ p := by
    by_contra! bad
    have high := Finset.sum_lt_sum_of_nonempty univ_nonempty (fun r _ => bad r)
    have nz : (Fintype.card R : ℝ) ≠ 0 := by positivity
    rw [sum_const,card_univ,nsmul_eq_mul,show (Fintype.card R : ℝ)*p = M from mul_div_cancel₀ _ nz] at high
    exact (not_lt_of_ge total) high
  obtain ⟨r,le⟩ := avg
  refine ⟨r,le_min ((le_max_left _ _).trans le) ?_⟩
  by_cases pos : pathEnergy s ρ (v r) < M
  · obtain ⟨hp,e,cover,deficit⟩ := affected r pos
    have hl := (rate_bound hs hs' hr (hw r) (hv r) hp (by rw [base]; exact pos) e cover deficit).1
    rw [mul_comm (lossScale s ρ),← div_le_iff₀ hl]
    exact (Real.sqrt_le_iff.mp ((le_max_right _ _).trans le)).2
  · exact (sub_nonpos.mpr (le_of_not_gt pos)).trans (mul_nonneg (lossScale_nonneg hs hr) (sq_nonneg _))

#check member_loss
#print axioms member_loss
end SliceCore.TensorTransport.Power
