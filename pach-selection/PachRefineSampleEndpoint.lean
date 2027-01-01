module

public import PachRefineSampleCompare

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open Filter Finset Real WithLp

def centerTheorem : Prop := ∀ {d : ℕ} {Ω : Type} [Fintype Ω] (X : Ω → Fin d → ℝ) (p : Ω → ℝ),
  16 ≤ d → (∀ j, ‖toLp 2 (X j)‖ = 1) → (∀ j, 0 < p j) → ∑ j, p j = 1 →
    ∀ {r : ℝ}, 2 ≤ r*d → r ≤ 1 → Nonempty (Stable X p r)

def comparisonTheorem : Prop := ∀ e : ℝ, 0 < e → e < 1/100 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ d : ℕ in atTop, comparisonAt d e c C

lemma sample_rays (center : centerTheorem) (moment : comparisonTheorem) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop, WeightedRays k (retained A ε k) := by
  let e := min ε (1/200)
  have he : 0 < e := lt_min hε (by norm_num)
  have small : e < 1/100 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have low : e ≤ ε := min_le_left _ _
  obtain ⟨c,C,hc,hC,compare⟩ := moment e he small
  have next : Tendsto (fun k : ℕ => k+1) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_succ k) tendsto_id
  refine ⟨4*C+5,by positivity,?_⟩
  filter_upwards [shift_schedule,next.eventually compare,next.eventually (power_schedule he hc)] with k T cmp S
  have dim : 16 ≤ k+1 := S.large
  have hd : 4 ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (by omega : 4 ≤ k+1)
  have hr : 2 ≤ centerRadius (k+1)*((k+1:ℕ):ℝ) := large_radius hd
  have sm : centerRadius (k+1) ≤ 1 := by unfold centerRadius; linarith only [S.small]
  intro Ω _ _ p hp hs V det
  apply radial_selection V p hp hs det
  intro X unit nonzero iso
  let P := fun i => Classical.choice (pack_exists (Classical.choice
    (center (X i) (p i) dim (unit i) (hp i) (hs i) hr sm)) (Nat.succ_pos k))
  exact compared_retention he small low hC S T cmp P (fun i j => (hp i j).le) hs unit nonzero iso

theorem sample_rates (center : centerTheorem) (moment : comparisonTheorem) {ε : ℝ} (hε : 0 < ε) :
    (∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop, WeightedGuarantees k (retained A ε k) ∧
      Guarantees k (retained A ε k) ∧ MeasureGuarantees k (retained A ε k)) ∧
    LogError selectionConstant ε ∧ LogError measureSelectionConstant ε := by
  obtain ⟨A,ha,h⟩ := sample_rays center moment hε
  obtain ⟨finite,both⟩ := transfer_rays hε ha h
  exact ⟨⟨A,ha,finite⟩,both⟩

end PachSelection.Refine
