module

public import FormulaComposition.SmoothAgreement
public import FormulaComposition.JumpDual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Real Grid
open scoped Classical

variable {k : ℕ}

def threshold (t : ℕ) (z : Bits k) := decide (t ≤ level z)
def exactLevel (t : ℕ) (z : Bits k) := decide (level z = t)
def majority (z : Bits k) := threshold ((k + 1) / 2) z

def Central (α : ℝ) (H : Bits k → Bool) : Prop :=
  H = majority ∨ ∃ t : ℕ, α * k ≤ t ∧ (t : ℝ) ≤ (1 - α) * k ∧
    (H = threshold t ∨ H = exactLevel t)

private theorem central_jump {α : ℝ} (hα : 0 < α) (hk : 3 ≤ k) {H : Bits k → Bool}
    (h : Central α H) : ∃ t : ℕ, min α (1 / 3) * k ≤ t ∧
      (t : ℝ) + min α (1 / 3) * k ≤ k ∧ Jump H t := by
  have hcase : ∃ t : ℕ, min α (1 / 3) * k ≤ t ∧ (t : ℝ) + min α (1 / 3) * k ≤ k ∧
      (H = threshold t ∨ H = exactLevel t) := by
    rcases h with rfl | ⟨t, ht, ht', h⟩
    · refine ⟨(k + 1) / 2, ?_, ?_, .inl rfl⟩
      · have h₁ : (k : ℝ) ≤ 3 * (((k + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast (show k ≤ 3 * ((k + 1) / 2) by omega)
        linarith [mul_le_mul_of_nonneg_right (min_le_right α ((1 : ℝ) / 3)) (Nat.cast_nonneg (α := ℝ) k)]
      · have h₁ : 3 * (((k + 1) / 2 : ℕ) : ℝ) ≤ 2 * k := by exact_mod_cast (show 3 * ((k + 1) / 2) ≤ 2 * k by omega)
        linarith [mul_le_mul_of_nonneg_right (min_le_right α ((1 : ℝ) / 3)) (Nat.cast_nonneg (α := ℝ) k)]
    · have hs := mul_le_mul_of_nonneg_right (min_le_left α (1 / 3)) (Nat.cast_nonneg (α := ℝ) k)
      exact ⟨t, hs.trans ht, by linarith, h⟩
  obtain ⟨t, ht, ht', h⟩ := hcase
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have ht0 : 0 < t := Nat.cast_pos.mp ((show 0 < min α (1 / 3) * k by positivity).trans_le ht)
  refine ⟨t, ht, ht', true, ?_, ?_⟩
  · intro z hz; rcases h with rfl | rfl <;> simp [threshold, exactLevel, hz]
  · intro z hz; rcases h with rfl | rfl <;> simp [threshold, exactLevel, hz] <;> omega

/-- Corollary 3.1. The same dual witness, chosen before the tables, works
for all input widths and both table laws. -/
theorem threshold_outer (wang : Wang) (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hγ' : γ < 1 / 2) :
    ∃ c b d : ℝ, 0 < c ∧ 0 < b ∧ 0 < d ∧ ∃ k₀ u₀ : ℕ, ∀ k ≥ k₀,
      ∀ H : Bits k → Bool, Central α H → ∃ ψ : Bits k → ℝ, ∀ u ≥ u₀,
      (prob (fun w : Fin k → Fair (Bits u) =>
        ¬ LowAgreement H ψ γ (leafBudget c k u) (draw Subtype.val w)) ≤ exp (-b * k * 2 ^ u)) ∧
      ((k : ℝ) ≤ (2 : ℝ) ^ (d * (2 : ℝ) ^ u) →
        prob (fun R : Tables k (Bits u) => ¬ LowAgreement H ψ γ (leafBudget c k u) R) ≤
          exp (-d * 2 ^ u)) := by
  obtain ⟨r, hr⟩ := exists_nat_gt (14 / γ)
  have hr0 : (0 : ℝ) < r := lt_trans (by positivity) hr
  have hr1 : 1 ≤ r := Nat.cast_pos.mp hr0
  have hrγ : 14 / (r : ℝ) ≤ γ := (div_le_iff₀ hr0).mpr (by linarith [(div_lt_iff₀ hγ).mp hr])
  let a := min α (1 / 3)
  let δ := a / (2 * r)
  have ha : 0 < a := by unfold a; positivity
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := by
    rw [show δ = _ from rfl, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)]
    unfold a; linarith [min_le_right α (1 / 3), show (1 : ℝ) ≤ r by exact_mod_cast hr1]
  let C := 1 / δ
  have hC : 0 < C := by unfold C; positivity
  let B := 2 * C + 2
  obtain ⟨c, hc, D₀, u₀, h⟩ := smooth_composition wang C γ hC.le hγ (by linarith)
  obtain ⟨k₀, hk₀⟩ := linear_degree_range hd hd1 D₀
  refine ⟨c * δ ^ 2, rate B * δ, cutoff B δ, by positivity, mul_pos (rate_pos _) hd,
    cutoff_pos _ hd, max 3 k₀, u₀, ?_⟩
  intro k hk H hH
  let m := ⌊δ * k⌋₊
  obtain ⟨hm, hmD, hdm, hmd, _⟩ := hk₀ k ((le_max_right _ _).trans hk)
  obtain ⟨t, ht, ht', hj⟩ := central_jump hα ((le_max_left _ _).trans hk) hH
  have hs : 2 * (r : ℝ) * m ≤ a * k := by
    refine (mul_le_mul_of_nonneg_left hmd (by positivity : 0 ≤ 2 * (r : ℝ))).trans_eq ?_
    unfold δ; field_simp
  have ht1 : 2 * r * m ≤ t := by exact_mod_cast hs.trans ht
  have ht2 : t + 2 * r * m ≤ k := by exact_mod_cast (add_le_add le_rfl hs).trans ht'
  have hdk : 2 * m ≤ k := by nlinarith
  have hdC : (k : ℝ) ≤ 2 * C * (2 * m : ℕ) := by
    have hh := mul_le_mul_of_nonneg_left hdm hC.le
    have he : C * (δ * k) = k := by unfold C; field_simp
    rw [he] at hh
    change (k : ℝ) ≤ C * (2 * m : ℕ) at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨ψ, hψ⟩ := jump_dual hj ht1 ht2 hm hr1 hγ (by linarith) hrγ hdC
  refine ⟨ψ, fun u hu => ?_⟩
  obtain ⟨hb, hu'⟩ := h k _ u hmD hdk hu _ H ψ (by linarith) hψ
  constructor
  · refine le_trans (prob_mono ?_) (hb.trans ?_)
    · intro w hbad hh; exact hbad (hh.lowAgreement hc.le hd.le hdm)
    · apply exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      change -rate B * _ ≤ _
      linarith [mul_le_mul_of_nonneg_left hdm (rate_pos B).le]
  · intro hku
    refine le_trans (prob_mono ?_) (hu' δ hd hd1 hdm hku)
    intro R hbad hh; exact hbad (hh.lowAgreement hc.le hd.le hdm)

end FormulaComposition.Smooth
