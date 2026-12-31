module

public import LogBrunn
public import ApexProfileReduction

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexGap ApexProfile ApexSlope.Bary MeasureTheory Filter Topology Real
variable {k m : ℕ}

/-- This only concerns a fixed log-affine density and closed convex
    source sections. A general functional inequality is not needed. -/
theorem weighted_log {K L T : Set (Chart k)} (cK : IsClosed K) (cL : IsClosed L) (cT : IsClosed T)
    (vK : Convex ℝ K) (vL : Convex ℝ L)
    (iK : IntegrableOn density K) (iL : IntegrableOn density L) (iT : IntegrableOn density T)
    (pK : 0 < weight K) (pL : 0 < weight L) (pT : 0 < weight T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1)
    (sub : ∀ x ∈ K, ∀ y ∈ L, a • x+b • y ∈ T) :
    a * log (weight K)+b * log (weight L) ≤ log (weight T) := by
  have hK := trunc_limit iK
  have hL := trunc_limit iL
  have hT := trunc_limit iT
  refine le_of_tendsto_of_tendsto (((hK.log pK.ne').const_mul a).add ((hL.log pL.ne').const_mul b))
    (hT.log pT.ne') ?_
  filter_upwards [eventually_gt_atTop 0,hK.eventually (lt_mem_nhds pK),hL.eventually (lt_mem_nhds pL)]
    with n hn h₁ h₂
  exact trunc_log hn cK cL cT vK vL h₁ h₂ ha hb hab sub

private lemma positive (hm : 0 < m) (X Y t : ℝ) (hy : exp Y < 2) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    0 < weight (logs m (t*X) (t*Y)) := by
  have le : exp (t*Y) < 2 := by
    rcases le_total Y 0 with l|l
    · have e := exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos ht.1 l)
      rw [exp_zero] at e
      linarith only [e]
    exact (exp_le_exp.mpr (mul_le_of_le_one_left l ht.2)).trans_lt hy
  have p := overlap_pos hm (t*X) (t*Y) le
  rw [overlap_integral hm] at p
  exact pos_of_mul_pos_right p (constant_pos m).le

/-- Log-concavity along every segment used by the apex theorem. -/
theorem marginal (hm : 0 < m) : Concavity m := by
  intro X Y hy _
  let K := fun t : ℝ => logs m (t*X) (t*Y)
  have p (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : 0 < weight (K t) := positive hm X Y t hy ht
  have e (t) (ht : t ∈ Set.Icc (0:ℝ) 1) :
      log (overlap m (t*X) (t*Y)) = log (constant m) + log (weight (K t)) := by
    rw [overlap_integral hm]
    exact log_mul (constant_pos m).ne' (p t ht).ne'
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy' a b ha hb hab
  have ht := convex_Icc (𝕜 := ℝ) (0:ℝ) 1 hx hy' ha hb hab
  have sub : ∀ u ∈ K x, ∀ v ∈ K y, a • u + b • v ∈ K (a • x + b • y) := by
    intro u hu v hv
    simpa only [K,smul_eq_mul,add_mul,mul_assoc] using log_mix ha hb hab hu hv
  have r := weighted_log (K:=K x) (L:=K y) (T:=K (a • x+b • y))
    (logs_closed _ _ _) (logs_closed _ _ _) (logs_closed _ _ _) (logs_convex _ _ _) (logs_convex _ _ _)
    (log_integrable hm _ _) (log_integrable hm _ _) (log_integrable hm _ _)
    (p x hx) (p y hy') (p _ ht) ha hb hab sub
  dsimp only
  rw [e x hx,e y hy',e _ ht]
  simp only [smul_eq_mul] at r ⊢
  linarith only [r,congrArg (· * log (constant m)) hab]

end PachSelection.LogLift
