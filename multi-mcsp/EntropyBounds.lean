module

public import EntropyError
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Series
open Finset Classical Filter

private theorem room {η : ℝ} (h : 0 < η) : ∀ᶠ s : ℕ in atTop, 1/η ≤ η*s := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_ge_atTop (1/η/η)] with s hs
  exact ((div_le_iff₀ h).mp hs).trans_eq (mul_comm _ _)

private theorem arity_small {F : ℕ → Family} (opt : Optimal F) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ s in atTop, (((F s).d+2:ℕ):ℝ) ≤ δ*s := by
  have lim : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have tiny : (fun s : ℕ => Real.log (s:ℝ)) =o[atTop] (fun s => (s:ℝ)) := by
    simpa only [Real.rpow_one,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).comp_tendsto lim
  filter_upwards [opt 1 zero_lt_one,eventually_ge_atTop 2,tiny.bound (show 0 < δ/8 by positivity)]
    with s ok large bound
  have one : (1:ℝ) < s := by exact_mod_cast (show 1 < s by omega)
  have lp := Real.log_pos one
  rw [Real.norm_of_nonneg lp.le,Real.norm_of_nonneg (Nat.cast_nonneg _)] at bound
  have two : (0:ℝ) < Real.log 2 := by linarith [log_two]
  have first : Real.logb 2 s ≤ 2*Real.log s := by
    rw [Real.logb,div_le_iff₀ two]
    nlinarith [log_two]
  have second := Real.log_le_sub_one_of_pos (Real.logb_pos (by norm_num : (1:ℝ) < 2) one)
  have scaleBound : scale s ≤ 4*Real.log s := by
    rw [scale,Real.logb,div_le_iff₀ two]
    nlinarith [log_two]
  linarith [ok.2.2.1]

/-- Uniform scalar upper bound at the moving integer budget, before the
    choice of any encoding or input type. -/
theorem scalar_upper (c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ s : ℕ in atTop, ∀ (U : Type) [Fintype U],
      ((Fintype.card U+1:ℕ):ℝ) ≤ δ*s →
      Real.log (#{f : Table U | Fits {f} (budget c s)} : ℝ) ≤
        (s:ℝ)*Real.log s + (Real.log 4-1+c)*s + ε*s := by
  let η := min (ε/40) (1/2)
  have pos : 0 < η := by unfold η; positivity
  have small : η ≤ 1/2 := min_le_right _ _
  have fee : 34*η ≤ ε := by linarith [show η ≤ ε/40 from min_le_left _ _]
  refine ⟨η^2,by positivity,?_⟩
  filter_upwards [room pos,moving_budget c pos small] with s hs step
  intro U inst width
  obtain ⟨lo,up,main⟩ := step
  have count := scalar_count_log (U := U) lo
  dsimp only at count
  have one : (1:ℝ) ≤ ((Fintype.card U+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos _
  obtain ⟨a,b⟩ := remainder pos (by linarith) hs (Nat.one_le_cast.mpr lo) up one width
  linarith only [a,b,main,count,one,mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg (α := ℝ) s)]

attribute [local instance] Multi.UnorderedGap.tableEq

private theorem family_bound {D : Type} [Fintype D] {s : ℕ} (sp : 1 ≤ s)
    (A : Finset (Finset (Table D))) (ne : A.Nonempty)
    (valid : ∀ T ∈ A, AllGatesSet T s) :
    let u := ((Fintype.card D + 1 : ℕ) : ℝ)
    Real.log (A.card : ℝ) ≤ entropy s + u*(2+Real.log ((s+u)/u)) + Real.log s + 1 := by
  let all := univ.filter fun T : Finset (Table D) => AllGatesSet T s
  have sub : A ⊆ all := fun T h => mem_filter.mpr ⟨mem_univ _,valid T h⟩
  have low : Real.log (A.card : ℝ) ≤ Real.log (all.card : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr ne.card_pos) (Nat.cast_le.mpr (card_le_card sub))
  exact low.trans (allGates_count_log sp (ne.mono sub))

private theorem error_bound {s u η ε : ℝ} (pos : 0 < η) (small : η ≤ 1)
    (fee : 29*η ≤ ε) (hs : 1/η ≤ η*s) (sp : 1 ≤ s) (one : 1 ≤ u) (cap : u ≤ η^2*s) :
    u*(2+Real.log ((s+u)/u)) + Real.log s + 1 ≤ ε*s := by
  obtain ⟨a,b⟩ := remainder pos small hs sp (by linarith) one cap
  linarith only [a,b,Real.log_nonneg one,Real.log_nonneg (show 1 ≤ s+1 by linarith),
    Real.sqrt_nonneg (2*s),mul_le_mul_of_nonneg_right fee (show 0 ≤ s by linarith)]

/-- Every optimal sequence, not just a specially chosen subsequence, has
    the full entropy asymptotic and the matching two-sided arity estimate. -/
theorem entropy_window {F : ℕ → Family} (opt : Optimal F) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ s in atTop, Attains s ε (F s) ∧ scale s ≤ (((F s).d+2:ℕ):ℝ) ∧
      Real.log ((F s).sets.card:ℝ) ≤ entropy s + ε*s := by
  let η := min (ε/40) (1/2)
  have pos : 0 < η := by unfold η; positivity
  have small : η ≤ 1 := (min_le_right _ _).trans (by norm_num : (1:ℝ)/2 ≤ 1)
  have fee : 29*η ≤ ε := by linarith [show η ≤ ε/40 from min_le_left _ _]
  filter_upwards [room pos,opt ε he,arity_small opt (pow_pos pos 2),eventually_ge_atTop 2]
    with s hs fit cap large
  refine ⟨fit,arity_lower large fit,?_⟩
  have sp : 1 ≤ s := by omega
  have count := family_bound sp (F s).sets fit.1 (fun T h => (fit.2.1 T h).1)
  simp only [Fintype.card_fin] at count
  have one : (1:ℝ) ≤ (((F s).d+2:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ (F s).d+2 by omega)
  have err := error_bound pos small fee hs (Nat.one_le_cast.mpr sp) one cap
  rw [add_assoc] at err
  refine count.trans ?_
  rw [add_assoc _ _ (1 : ℝ), add_assoc]
  exact add_le_add le_rfl err

end Multi.UnorderedGap.Series
