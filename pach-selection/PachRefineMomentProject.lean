module

public import PachRefineMomentSize
public import PachForcing

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Matrix Real Metric WithLp Finset Module MeasureTheory
open scoped Pointwise
variable {d : ℕ} {K : Fin d → Set (Space d)} {Y : Fin d → Space d} {I : Finset (Fin d)}
  {P : Fin d → Map d} {x : ℝ}

lemma entropy_cost {q : ℕ} (hq : 0 < q) (hd : 0 < d) (s x : ℝ) :
    (q:ℝ)*log ((d:ℝ)/q) ≤ s*x*q+d*exp (-s*x) := by
  have qp : (0:ℝ) < q := by positivity
  have dp : (0:ℝ) < d := by positivity
  have z := log_le_sub_one_of_pos (mul_pos (div_pos dp qp) (exp_pos (-s*x)))
  rw [log_mul (div_pos dp qp).ne' (exp_pos _).ne',log_exp] at z
  have pay := mul_le_mul_of_nonneg_left z qp.le
  rw [mul_sub,mul_one,← mul_assoc (q:ℝ),mul_div_cancel₀ _ qp.ne'] at pay
  linarith only [pay,qp]

lemma sum_fibers (hc : ∀ i, IsCompact (K i)) (hn : ∀ i, (K i).Nonempty)
    (unit : ∀ i, ∀ v ∈ K i, ‖v‖ ≤ 1) (hd : 0 < d) (lt : I.card < d)
    (large : ∀ i v, ‖v‖ ≤ ‖P i v‖) (pos : 0 < (gramOn Y I).det)
    (bound : ∀ i, ∀ z ∈ K i + closedBall 0 (exp (-x)), ‖P i z‖ ≤ 3) :
    let n := (d:ℝ)-I.card
    (d:ℝ)*(∑ i ∈ univ \ I, log (enlargedRadius (K i) x)) +
        (∑ i ∈ univ \ I, log (jac (P i) Y I))/2 -
        n*((I.card:ℝ)*log 3+I.card/2*(1+log ((d:ℝ)/I.card))) ≤
      n*(log (√(gramOn Y I).det) + projectedLog K x I (sp Y I)) := by
  intro n
  rcases I.eq_empty_or_nonempty with rfl | ne
  · have h := projectedLog_empty (x := x) hd K hc hn unit
    rw [log_prod (fun i _ => (enlargedRadius_pos hd (hc i) (hn i) x).ne')] at h
    have bot : sp Y ∅ = ⊥ := by
      apply bot_unique
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (Finset.notMem_empty _ j.property).elim
    simpa [n,bot,jac,gramOn] using mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) d)
  have q := card_pos.mpr ne
  have np : 0 < n := sub_pos.mpr (Nat.cast_lt.mpr lt)
  have one (i) := (projected_volume_log_lower (x := x) q lt (sp Y I) (hc i) (hn i)
    (fiber Y I (P i) q pos (large i) _ (bound i))).2
  have all := sum_le_sum (s := univ \ I) fun i _ => one i
  simp only [← Finset.mul_sum,sum_add_distrib,sum_sub_distrib,← Finset.sum_div,sum_const,
    nsmul_eq_mul,card_sdiff_of_subset (subset_univ I),card_univ,Fintype.card_fin,Nat.cast_sub lt.le] at all
  rw [Real.log_sqrt pos.le,projectedLog]
  conv_rhs => rw [mul_add,mul_div_cancel₀ _ np.ne']
  unfold n
  linarith only [all]

end PachSelection.Refine
