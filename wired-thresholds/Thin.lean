import Power
import Modes

/-! # Simultaneous thinning by coloring the coordinates -/
namespace WiredThresholds
open Finset Real
open scoped BigOperators
noncomputable section
variable {Y T : Type} [Fintype Y] [DecidableEq Y] [Fintype T]

private def monoEvent {B : ℕ} (S : Finset Y) (c : Fin B) (x : Y → Fin B) : ℝ :=
  if ∀ i ∈ S, x i = c then 1 else 0

private lemma mono_mean {B : ℕ} [NeZero B] (S : Finset Y) (c : Fin B) :
    (𝔼 x, monoEvent S c x) = (1 / (B : ℝ)) ^ S.card := by
  let f (i : Y) (v : Fin B) : ℝ := if i ∈ S then if v = c then 1 else 0 else 1
  have eq (x : Y → Fin B) : monoEvent S c x = ∏ i, f i (x i) := by
    by_cases h : ∀ i ∈ S, x i = c
    · rw [monoEvent, ite_eq_left h]
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ S
      · simp [f, hi, h i hi]
      · simp [f, hi]
    · rw [monoEvent, ite_eq_right h]
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      exact (prod_eq_zero (mem_univ i) (by simp [f, hi, hne])).symm
  have avg (i : Y) : (𝔼 v, f i v) = if i ∈ S then 1 / (B:ℝ) else 1 := by
    by_cases hi : i ∈ S
    · simp [f, hi]
    · simp [f, hi]
  simp_rw [eq, mean_product f, avg]
  rw [← prod_filter]; simp

private def conflicts {B : ℕ} (D : Finset Y) (r : ℕ) (x : Y → Fin B) : ℝ :=
  ∑ c, ∑ S ∈ D.powersetCard (r + 1), monoEvent S c x

private lemma conflicts_nonneg {B : ℕ} (D : Finset Y) (r : ℕ) (x : Y → Fin B) :
    0 ≤ conflicts D r x := by
  unfold conflicts monoEvent
  exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num

private lemma conflicts_pos {B : ℕ} (D : Finset Y) (r : ℕ) (x : Y → Fin B) (c : Fin B)
    (h : r < (D.filter (fun i => x i = c)).card) : 1 ≤ conflicts D r x := by
  obtain ⟨S, hs, hc⟩ := exists_subset_card_eq h
  have ht : S ∈ D.powersetCard (r + 1) := mem_powersetCard.mpr ⟨hs.trans (filter_subset _ _),hc⟩
  have hn (a : Fin B) (s : Finset Y) : 0 ≤ monoEvent s a x := by
    unfold monoEvent; split <;> norm_num
  unfold conflicts
  refine le_trans ?_ (single_le_sum (fun a _ => sum_nonneg fun s _ => hn a s) (mem_univ c))
  refine le_trans ?_ (single_le_sum (fun s _ => hn c s) ht)
  rw [monoEvent, ite_eq_left (fun i hi => (mem_filter.mp (hs hi)).2)]

private lemma conflicts_mean {B : ℕ} [NeZero B] (D : Finset Y) (r : ℕ)
    {t : ℝ} (hd : (D.card : ℝ) ≤ t) :
    (𝔼 x : Y → Fin B, conflicts D r x) ≤ D.card * (t / B) ^ r := by
  have hB : (0 : ℝ) < B := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne B)
  have eq (c : Fin B) : (∑ S ∈ D.powersetCard (r+1), 𝔼 x, monoEvent S c x) =
      (D.card.choose (r+1) : ℝ) * (1 / (B:ℝ)) ^ (r+1) := by
    calc
      _ = ∑ _ ∈ D.powersetCard (r+1), (1 / (B:ℝ)) ^ (r+1) := by
        refine sum_congr rfl fun S hs => ?_
        rw [mono_mean, (mem_powersetCard.mp hs).2]
      _ = _ := by rw [sum_const, card_powersetCard, nsmul_eq_mul]
  unfold conflicts
  rw [expect_sum_comm]
  simp_rw [expect_sum_comm, eq]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hb : (D.card.choose (r+1) : ℝ) ≤ (D.card : ℝ) ^ (r+1) := by
    exact_mod_cast Nat.choose_le_pow D.card (r+1)
  calc
    _ ≤ (B:ℝ) * ((D.card : ℝ) ^ (r+1) * (1 / (B:ℝ)) ^ (r+1)) := by gcongr
    _ = D.card * ((D.card : ℝ) / B) ^ r := by
      simp only [div_pow, pow_succ, one_pow]
      field_simp
    _ ≤ _ := by gcongr

/-- The selected color class is large on the information set; no table
contains more than `r` of its positions. Empty supports cost nothing. -/
theorem thin_color (D : T → Finset Y) (I : Finset Y) {B r : ℕ} (hB : 0 < B)
    {t : ℝ} (hd : ∀ j, ((D j).card : ℝ) ≤ t)
    (hsmall : (∑ j, ((D j).card : ℝ)) * (t / B) ^ r < 1) :
    ∃ S ⊆ I, I.card ≤ B * S.card ∧ ∀ j, (D j ∩ S).card ≤ r := by
  have : NeZero B := ⟨hB.ne'⟩
  have h : ∃ x : Y → Fin B, ∀ j c, ((D j).filter (fun i => x i = c)).card ≤ r := by
    by_contra! bad
    have lower : 1 ≤ 𝔼 x : Y → Fin B, ∑ j, conflicts (D j) r x := by
      apply le_expect univ_nonempty
      intro x _
      obtain ⟨j, c, hj⟩ := bad x
      exact (conflicts_pos (D j) r x c hj).trans (single_le_sum
        (fun k _ => conflicts_nonneg (D k) r x) (mem_univ j))
    rw [expect_sum_comm] at lower
    rw [sum_mul] at hsmall
    exact hsmall.not_ge (lower.trans (sum_le_sum fun j _ => conflicts_mean (D j) r (hd j)))
  obtain ⟨x, hx⟩ := h
  obtain ⟨c, _, hc⟩ := exists_max_image univ (fun a => (I.filter (fun i => x i = a)).card)
    univ_nonempty
  refine ⟨I.filter (fun i => x i = c), filter_subset _ _, ?_, fun j => ?_⟩
  · have hh := sum_le_card_nsmul univ _ _ hc
    rw [sum_card_fiberwise_eq_card_filter, card_univ, Fintype.card_fin, smul_eq_mul] at hh
    simpa using hh
  · refine (card_le_card ?_).trans (hx j c)
    intro i hi
    obtain ⟨hj, hu⟩ := mem_inter.mp hi
    exact mem_filter.mpr ⟨hj, (mem_filter.mp hu).2⟩

end
end WiredThresholds
