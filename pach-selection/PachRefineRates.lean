module

public import PachBorelRate
public import PachRetentionLoss

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Real Filter

def exponent (ε : ℝ) := 14/15 + ε

def retained (A ε : ℝ) (k : ℕ) := retainedFraction (fun n => A*((n:ℝ)+1)^(exponent ε)) k

lemma retained_pos (A ε : ℝ) (k : ℕ) : 0 < retained A ε k := retainedFraction_pos _ k

lemma retained_mono {ε η A : ℝ} (hn : 0 ≤ A) (he : ε ≤ η) (k : ℕ) : retained A η k ≤ retained A ε k := by
  have hp := ballKappa_pos (Nat.succ_pos k)
  unfold retained retainedFraction
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp) (add_le_add le_rfl he)) hn))

def LogError (f : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, |log (f k) - (k:ℝ)/2 * log (exp 1/(2*π*k))| ≤ C*(k:ℝ)^(exponent ε)

lemma transfer_logs {ε A : ℝ} (he : 0 < ε) (ha : 0 ≤ A) {f : ℕ → ℝ}
    (lower : ∀ᶠ k in atTop, retained A ε k ≤ f k) (upper : ∀ k, f k ≤ selectionConstant k) :
    LogError f ε := by
  have hv : 1-exponent ε < 1 := by unfold exponent; linarith only [he]
  have bounds : ∀ᶠ k : ℕ in atTop, exp (-(A*((k:ℝ)+1)^(1-(1-exponent ε)))) /
      ((k.factorial:ℝ)*ballKappa (k+1)) ≤ f k := by
    rw [sub_sub_cancel]
    exact lower
  have result := log_rate_of_selection_bounds hv ha bounds
    ((eventually_gt_atTop 0).mono fun k hk => (upper k).trans (selectionConstant_upper hk))
  rw [sub_sub_cancel] at result
  exact result

lemma transfer_rays {ε A : ℝ} (he : 0 < ε) (ha : 0 ≤ A)
    (h : ∀ᶠ k : ℕ in atTop, WeightedRays k (retained A ε k)) :
    (∀ᶠ k : ℕ in atTop, WeightedGuarantees k (retained A ε k) ∧ Guarantees k (retained A ε k) ∧
      MeasureGuarantees k (retained A ε k)) ∧
    LogError selectionConstant ε ∧ LogError measureSelectionConstant ε := by
  have lower := h.mono fun k hk => hk.weighted (retained_pos A ε k)
  have all := lower.mono fun k hw => And.intro hw (And.intro hw.guarantees (hw.measures (retained_pos A ε k)))
  exact ⟨all,transfer_logs he ha (all.mono fun _ h₀ => h₀.2.1.le_selectionConstant) (fun _ => le_rfl),
    transfer_logs he ha (all.mono fun _ h₀ => h₀.2.2.le_constant) measureSelectionConstant_le⟩

end PachSelection.Refine
