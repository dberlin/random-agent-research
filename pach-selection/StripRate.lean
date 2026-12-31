module

public import StripVolume

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound
open Filter Real MeasureTheory OrthantWitness Finset
open scoped Topology

/-- The loss is uniform over the row law, all allowed choices of signs
    and every retained sublist with the stated deletion budget. -/
def DeletionGuarantee (d : ℕ) (M ξ L : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (p : ι → ℝ) (y : ι → Fin d → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → Coupling p y M ξ →
    ∀ s : Finset ι, (∑ i ∈ sᶜ, p i) ≤ 2/(d:ℝ)^3 →
      ballKappa d * exp (-L) ≤ volume.real (capHull y s)

private lemma positive_density {d : ℕ} {ι : Type} [Fintype ι] {p : ι → ℝ} {y : ι → Fin d → ℝ}
    {M ξ : ℝ} (sum : ∑ i, p i = 1) (c : Coupling p y M ξ) : 0 < M := by
  have h := c.density Set.univ MeasurableSet.univ
  have e (i : ι) : (c.law i).real Set.univ = 1 := by
    let _ : IsProbabilityMeasure (c.law i) := c.prob i
    exact probReal_univ
  simp only [e,mul_one,sum] at h
  exact pos_of_mul_pos_left (zero_lt_one.trans_le h) (div_nonneg measureReal_nonneg measureReal_nonneg)

private lemma finite {d : ℕ} {M ξ H : ℝ} (hd : 2 ≤ d) (hx : 0 ≤ ξ)
    (hH : 0 < M → log M ≤ H) (small : M * √(d:ℝ) * ξ ≤ 1/32) :
    DeletionGuarantee d M ξ |log 2 + H + d * log (1+32*M*√(d:ℝ)*ξ)| := by
  intro ι inst dec p y hp sum c s del
  have hM := positive_density sum c
  have h := (density_deletion hd hp sum hM hx c small del).2
  have hpos : 0 < stripLoss d M ξ := by unfold stripLoss; positivity
  refine le_trans ?_ h
  rw [div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
  rw [← exp_log hpos,← exp_neg,exp_le_exp,neg_le_neg_iff]
  refine le_trans ?_ (le_abs_self _)
  rw [stripLoss,log_mul (by positivity) (by positivity),log_pow,log_mul (by norm_num) hM.ne']
  linarith only [hH hM]

lemma deletion_rate_of_bound {M ξ H : ℕ → ℝ}
    (hH : Tendsto (fun d => H d/(d:ℝ)) atTop (𝓝 0))
    (upper : ∀ᶠ d in atTop, 0 < M d → log (M d) ≤ H d)
    (hn : ∀ᶠ d in atTop, 0 ≤ ξ d)
    (small : Tendsto (fun d => M d * √(d:ℝ) * ξ d) atTop (𝓝 0)) :
    ∃ L : ℕ → ℝ, (∀ d, 0 ≤ L d) ∧ Tendsto (fun d => L d/(d:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ d in atTop, DeletionGuarantee d (M d) (ξ d) (L d) := by
  let L (d : ℕ) := |log 2 + H d + d * log (1+32*M d*√(d:ℝ)*ξ d)|
  refine ⟨L,fun _ => abs_nonneg _,?_,?_⟩
  · have hd : Tendsto (fun d : ℕ => log 2/(d:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hh : Tendsto (fun d => log (1+32*M d*√(d:ℝ)*ξ d)) atTop (𝓝 0) := by
      have h := ((small.const_mul 32).const_add 1).log (by norm_num)
      simpa only [mul_zero,add_zero,log_one,mul_assoc] using h
    have h := ((hd.add hH).add hh).abs
    rw [zero_add,zero_add,abs_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with d hpos
    have hd' : (d:ℝ) ≠ 0 := by positivity
    have hdiv (x : ℝ) : |x|/(d:ℝ) = |x/d| := by
      rw [abs_div,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) d)]
    unfold L
    rw [hdiv,add_div,add_div,mul_div_cancel_left₀ _ hd']
  · filter_upwards [eventually_ge_atTop 2,hn,upper,
      small.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with d hd hx hM h
    exact finite hd hx hM h.le

/-- The criterion for subexponential density and error `o(1/(M√d))`. -/
theorem density_rate {M ξ : ℕ → ℝ}
    (density : Tendsto (fun d => log (M d)/(d:ℝ)) atTop (𝓝 0))
    (hn : ∀ᶠ d in atTop, 0 ≤ ξ d)
    (small : Tendsto (fun d => M d * √(d:ℝ) * ξ d) atTop (𝓝 0)) :
    ∃ L : ℕ → ℝ, (∀ d, 0 ≤ L d) ∧ Tendsto (fun d => L d/(d:ℝ)) atTop (𝓝 0) ∧
      ∀ᶠ d in atTop, DeletionGuarantee d (M d) (ξ d) (L d) :=
  deletion_rate_of_bound density (.of_forall fun _ _ => le_rfl) hn small

end PachSelection.LiftBound
