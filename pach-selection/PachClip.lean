module
public import Mathlib
@[expose] public section
namespace PachSelection
open Finset

theorem clip_normalization {d : ℕ} (hd : 0 < d) (z : Fin d → ℝ) (hz : ∀ i, 0 < z i)
    (E : Finset (Fin d)) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ ≤ 1)
    (hroom : (d : ℝ) * γ ≤ d - (E.card : ℝ)) :
    ∃ r : ℝ, 0 < r ∧ ∃ w : Fin d → ℝ,
      (∀ i, w i = min (r * z i) (if i ∈ E then 1 else 1 / γ)) ∧
      (∀ i, 0 < w i ∧ w i ≤ r * z i ∧ w i ≤ 1 / γ) ∧
      (∑ i ∈ Eᶜ, w i) = (d : ℝ) ∧ (∑ i, w i) ≤ 2 * (d : ℝ) ∧
      ((univ.filter fun i => w i < r * z i).card : ℝ) ≤ E.card + γ * d := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hcap : 1 ≤ 1 / γ := (le_div_iff₀ hγ).2 (by simpa using hγ₁)
  let f (r : ℝ) := ∑ i ∈ Eᶜ, min (r * z i) (1 / γ)
  let b := ∑ i ∈ Eᶜ, (1 / γ) / z i
  have hp (i : Fin d) (_ : i ∈ Eᶜ) : 0 ≤ (1 / γ) / z i :=
    div_nonneg (zero_le_one.trans hcap) (hz i).le
  have hb : 0 ≤ b := sum_nonneg hp
  have hf : Continuous f := by
    unfold f
    exact continuous_finsetSum _ fun i _ => (continuous_id.mul continuous_const).min continuous_const
  have hzero : f 0 = 0 := by simp [f, hγ.le]
  have htop : (d : ℝ) ≤ f b := by
    have hcard : (E.card : ℝ) + (Eᶜ.card : ℝ) = d := by
      exact_mod_cast (E.card_add_card_compl.trans (Fintype.card_fin d))
    calc
      (d : ℝ) ≤ (Eᶜ.card : ℝ) / γ := (le_div_iff₀ hγ).2 (by linarith)
      _ = ∑ _i ∈ Eᶜ, (1 : ℝ) / γ := by simp [div_eq_mul_inv]
      _ = f b := sum_congr rfl fun i hi =>
        (min_eq_right ((div_le_iff₀ (hz i)).1 (single_le_sum hp hi))).symm
  obtain ⟨r, hr, hrval⟩ := intermediate_value_Icc hb hf.continuousOn
    (show (d : ℝ) ∈ Set.Icc (f 0) (f b) from ⟨hzero.le.trans hd'.le, htop⟩)
  have hrpos : 0 < r := hr.1.lt_of_ne fun he => by
    rw [← he, hzero] at hrval
    exact hd'.ne hrval
  let w (i : Fin d) := min (r * z i) (if i ∈ E then 1 else 1 / γ)
  have hw (i : Fin d) : 0 < w i ∧ w i ≤ r * z i ∧ w i ≤ 1 / γ := by
    unfold w
    refine ⟨lt_min (mul_pos hrpos (hz i)) ?_, min_le_left _ _, (min_le_right _ _).trans ?_⟩
    · split <;> positivity
    · split
      · exact hcap
      · exact le_rfl
  have hsum : ∑ i ∈ Eᶜ, w i = (d : ℝ) := by
    refine Eq.trans (sum_congr rfl fun i hi => ?_) hrval
    simp [w, mem_compl.mp hi]
  refine ⟨r, hrpos, w, fun _ => rfl, hw, hsum, ?_, ?_⟩
  · have hn : ∑ i ∈ E, w i ≤ (E.card : ℝ) := by
      calc
        _ ≤ ∑ _i ∈ E, (1 : ℝ) := sum_le_sum fun i hi => by simp [w, hi]
        _ = _ := by simp
    rw [← sum_add_sum_compl E w, hsum]
    have he : (E.card : ℝ) ≤ d := by
      exact_mod_cast (card_le_univ E).trans_eq (Fintype.card_fin d)
    linarith
  · let S := Eᶜ.filter fun i => w i < r * z i
    have hs : (S.card : ℝ) ≤ γ * d := by
      calc
        _ = ∑ _i ∈ S, (1 : ℝ) := by simp
        _ = ∑ i ∈ S, γ * w i := by
          refine sum_congr rfl fun i hi => ?_
          obtain ⟨hiE, hlt⟩ := mem_filter.mp hi
          have heq : w i = 1 / γ := by
            simp only [w, ite_eq_right (mem_compl.mp hiE)] at hlt ⊢
            exact min_eq_right (by
              by_contra! h
              exact hlt.ne (min_eq_left h.le))
          rw [heq, mul_one_div, div_self hγ.ne']
        _ ≤ ∑ i ∈ Eᶜ, γ * w i := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun i _ _ => (mul_pos hγ (hw i).1).le
        _ = γ * d := by rw [← mul_sum, hsum]
    have hsub : (univ.filter fun i => w i < r * z i) ⊆ E ∪ S := by
      intro i hi
      by_cases he : i ∈ E
      · exact mem_union_left _ he
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_compl.mpr he, (mem_filter.mp hi).2⟩)
    exact le_trans (by exact_mod_cast (card_le_card hsub).trans (card_union_le E S) :
      ((univ.filter fun i => w i < r * z i).card : ℝ) ≤ E.card + (S.card : ℝ))
      (add_le_add_right hs _)

theorem clip_retained_unclipped {z w γ c : ℝ} (hz : 0 < z) (hc : 0 < c) (hw : w = z) :
    1 ≤ w * (1 + γ ^ 2 * c * z) / z := by
  rw [hw, le_div_iff₀ hz, one_mul, mul_add, mul_one]
  exact le_add_of_nonneg_right (by positivity)

theorem clip_omitted {z τ γ c : ℝ} (hz : 0 < z) (hτ : 0 ≤ τ) :
    τ * γ ^ 2 * c ≤ τ * (1 + γ ^ 2 * c * z) / z := by
  rw [le_div_iff₀ hz]
  linarith only [hτ]

theorem clip_retained_wide {z w γ c : ℝ} (hz : 0 < z) (hγ : 0 < γ)
    (hw : w = min z (1 / γ)) (hlt : w < z) :
    γ * c ≤ w * (1 + γ ^ 2 * c * z) / z := by
  rw [hw, min_eq_right (show 1 / γ ≤ z by
    by_contra! h
    exact hlt.ne (hw.trans (min_eq_left h.le)))]
  calc
    γ * c = 1 / γ * γ ^ 2 * c := by field_simp
    _ ≤ _ := clip_omitted hz (by positivity)

theorem clip_retained_narrow {z w γ c : ℝ} (hz : 0 < z)
    (hw : w = min z 1) (hlt : w < z) :
    γ ^ 2 * c ≤ w * (1 + γ ^ 2 * c * z) / z := by
  rw [hw, min_eq_right (show 1 ≤ z by
    by_contra! h
    exact hlt.ne (hw.trans (min_eq_left h.le)))]
  simpa only [one_mul] using clip_omitted (γ := γ) (c := c) hz zero_le_one

end PachSelection
