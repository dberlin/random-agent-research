module

public import StripMoment
import all StripRate

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open Filter Real MeasureTheory Finset WithLp
open scoped Topology

/-- The second alternative in the density consequences of Theorem 2‴.
    The cost is independent of cardinalities, signs, weights, color and
    deletion, and the same inverse-square mesh works at all densities. -/
theorem moment_rate {M : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (density : Tendsto (fun d => log (M d)/(d:ℝ)) atTop (𝓝 0)) :
    ∃ L : ℕ → ℝ, (∀ d, 0 ≤ L d) ∧ Tendsto (fun d => L d/(d:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ d : ℕ in atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
        (p : ι → ℝ) (y : ι → Fin d → ℝ), (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 →
        (∀ i, ‖toLp 2 (y i)‖ ≤ 1) → SecondMoment p y (c/d) → Coupling p y (M d) (1/(d:ℝ)^2) →
        ∀ s : Finset ι, (∑ i ∈ sᶜ, p i) ≤ 2/(d:ℝ)^3 →
          ballKappa d * exp (-L d) ≤ volume.real (capHull y s) := by
  let L (d : ℕ) := |log 2 + log (M d) + 1|
  refine ⟨L,fun _ => abs_nonneg _,?_,?_⟩
  · have h : Tendsto (fun d : ℕ => (log 2+1)/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t := (h.add density).abs
    rw [zero_add,abs_zero] at t
    apply t.congr'
    exact Eventually.of_forall fun d => by
      change |(log 2 + 1) / (d:ℝ) + log (M d) / d| = |log 2 + log (M d) + 1| / d
      rw [← add_div,abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d),add_right_comm]
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (4/c))] with d hd h
  intro ι inst dec p y hp hs hy hm coupled s del
  have big : 4 < c*d := by rw [mul_comm]; exact (div_lt_iff₀ hc).mp h
  have hM := positive_density hs coupled
  refine le_trans ?_ (moment_deletion hd hc big hp hs hy hm hM coupled del).2
  rw [div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_left _ (ballKappa_pos (by omega : 0 < d)).le
  rw [← exp_log (show 0 < 2*M d*exp 1 by positivity),← exp_neg,exp_le_exp,neg_le_neg_iff,
    log_mul (by positivity) (by positivity),log_mul (by norm_num) hM.ne',log_exp]
  exact le_abs_self _

end PachSelection.LiftBound
