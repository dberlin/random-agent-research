import Mathlib
import Basic
import Numeric
import Split

/-!
# The potential induction

`pot_induction` is the abstract induction on vertex sets: if every admissible pair `(S, F)` either
satisfies the bound `∑_F P ≤ pot C |S|` outright or can be cut into two nonempty parts at a cost
(potential of the crossing edges) of at most `Hn |S'| |S \ S'| / (4 log 2)`, then the bound holds
for every admissible pair, because `pot C` satisfies `pot C (a + b) = pot C a + pot C b +
Hn a b / (4 log 2)`.

The potential of an edge is `pf (xe e)`, which is `6/7, 1/2, 2/7` for `xe e = 1, 0, -1` and `0`
otherwise. Its slack `1 - (2 - xe) · pf xe` is nonnegative, and at least `1/7` when `xe ≠ 0`.

* `level0`: if every edge of `F` has `xe = 0`, then `∑_F pf ∘ xe ≤ pot 0 |S|`.
* `levelB`: if `K` varies by at most `7` on `S`, then `∑_F pf ∘ xe ≤ pot (21/2) |S|`.
-/

namespace InducedMatchingCovers

open Finset Real

set_option linter.unusedSectionVars false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {E : Finset (α × β)} {t : ℕ} {M : Fin t → Finset (α × β)}

/-- Edges of `F` with both endpoints in `S'`. -/
def restrict (S' : Finset (α ⊕ β)) (F : Finset (α × β)) : Finset (α × β) :=
  F.filter (fun e => Sum.inl e.1 ∈ S' ∧ Sum.inr e.2 ∈ S')

/-- Edges of `F` with exactly one endpoint in `S'`. -/
def crossing (S' : Finset (α ⊕ β)) (F : Finset (α × β)) : Finset (α × β) :=
  F.filter (fun e => ¬ (Sum.inl e.1 ∈ S' ↔ Sum.inr e.2 ∈ S'))

lemma inside_restrict (S' : Finset (α ⊕ β)) (F : Finset (α × β)) : Inside S' (restrict S' F) :=
  fun _ he => (Finset.mem_filter.mp he).2

lemma restrict_subset (S' : Finset (α ⊕ β)) (F : Finset (α × β)) : restrict S' F ⊆ F :=
  Finset.filter_subset _ _

lemma sum_decomp {S : Finset (α ⊕ β)} (S' : Finset (α ⊕ β)) {F : Finset (α × β)}
    (hin : Inside S F) (P : α × β → ℝ) :
    F.sum P = (restrict S' F).sum P + (restrict (S \ S') F).sum P + (crossing S' F).sum P := by
  rw [← Finset.sum_filter_add_sum_filter_not F (fun e => (Sum.inl e.1 ∈ S' ↔ Sum.inr e.2 ∈ S')),
    ← Finset.sum_filter_add_sum_filter_not (F.filter _) (fun e => Sum.inl e.1 ∈ S'),
    Finset.filter_filter, Finset.filter_filter]
  have h1 : F.filter (fun e => (Sum.inl e.1 ∈ S' ↔ Sum.inr e.2 ∈ S') ∧ Sum.inl e.1 ∈ S') =
      restrict S' F := by
    unfold restrict
    refine Finset.filter_congr (fun e _ => ?_)
    tauto
  have h2 : F.filter (fun e => (Sum.inl e.1 ∈ S' ↔ Sum.inr e.2 ∈ S') ∧ ¬ Sum.inl e.1 ∈ S') =
      restrict (S \ S') F := by
    unfold restrict
    refine Finset.filter_congr (fun e he => ?_)
    have := hin e he
    simp only [Finset.mem_sdiff]
    tauto
  rw [h1, h2]
  rfl

/-- The abstract potential induction. -/
theorem pot_induction (C : ℝ) (hC : 0 ≤ C) (P : α × β → ℝ)
    (Good : Finset (α ⊕ β) → Finset (α × β) → Prop)
    (hres : ∀ S F S', Good S F → S' ⊆ S → Good S' (restrict S' F))
    (hstep : ∀ S F, Good S F → Inside S F → F.Nonempty →
      F.sum P ≤ pot C S.card ∨
      ∃ S' ⊆ S, 0 < S'.card ∧ 0 < (S \ S').card ∧
        (crossing S' F).sum P ≤ Hn S'.card (S \ S').card / (4 * log 2)) :
    ∀ S F, Good S F → Inside S F → F.sum P ≤ pot C S.card := by
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
    intro F hG hin
    rcases F.eq_empty_or_nonempty with hF | hF
    · rw [hF, Finset.sum_empty]; exact pot_nonneg hC _
    rcases hstep S F hG hin hF with h | ⟨S', hS', h1, h2, hcross⟩
    · exact h
    have hss1 : S' ⊂ S := by
      rw [Finset.ssubset_iff_of_subset hS']
      obtain ⟨y, hy⟩ := Finset.card_pos.mp h2
      rw [Finset.mem_sdiff] at hy
      exact ⟨y, hy.1, hy.2⟩
    have hss2 : S \ S' ⊂ S := by
      rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
      obtain ⟨y, hy⟩ := Finset.card_pos.mp h1
      exact ⟨y, hS' hy, fun h => (Finset.mem_sdiff.mp h).2 hy⟩
    have i1 := ih S' hss1 (restrict S' F) (hres S F S' hG hS') (inside_restrict _ _)
    have i2 := ih (S \ S') hss2 (restrict (S \ S') F) (hres S F _ hG Finset.sdiff_subset)
      (inside_restrict _ _)
    have hcard : S.card = S'.card + (S \ S').card := by
      have := Finset.card_sdiff_add_card_eq_card hS'
      omega
    rw [sum_decomp S' hin P, hcard, pot_add]
    linarith

/-! ## Edge potentials -/

/-- The edge potential as a function of `xe`. -/
noncomputable def pf (x : ℤ) : ℝ :=
  if x = 1 then 6 / 7 else if x = 0 then 1 / 2 else if x = -1 then 2 / 7 else 0

lemma pf_nonneg (x : ℤ) : 0 ≤ pf x := by
  unfold pf; split_ifs <;> norm_num

lemma pf_le (x : ℤ) : pf x ≤ 6 / 7 := by
  unfold pf; split_ifs <;> norm_num

lemma slack_nonneg (x : ℤ) : 0 ≤ 1 - (2 - (x : ℝ)) * pf x := by
  unfold pf
  split_ifs with h1 h2 h3
  · subst h1; norm_num
  · subst h2; norm_num
  · subst h3; norm_num
  · norm_num

lemma slack_pos {x : ℤ} (hx : x ≠ 0) : 1 / 7 ≤ 1 - (2 - (x : ℝ)) * pf x := by
  by_cases h1 : x = 1
  · subst h1; norm_num [pf]
  by_cases h3 : x = -1
  · subst h3; norm_num [pf]
  simp only [pf, h1, hx, h3, ite_false]
  norm_num

/-- A good coordinate gives a cut of the form required by `pot_induction`. -/
lemma coord_cut {S : Finset (α ⊕ β)} {F : Finset (α × β)} (hin : Inside S F) (P : α × β → ℝ)
    (c : Fin t) (hA : 0 < cntBit M S c true) (hB : 0 < cntBit M S c false)
    (hc : ∑ e ∈ F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c), P e ≤
        Hn (cntBit M S c true) (cntBit M S c false) / (4 * log 2)) :
    ∃ S' ⊆ S, 0 < S'.card ∧ 0 < (S \ S').card ∧
      (crossing S' F).sum P ≤ Hn S'.card (S \ S').card / (4 * log 2) := by
  refine ⟨S.filter (fun y => bit M y c = true), Finset.filter_subset _ _, hA, ?_, ?_⟩
  · have : S \ S.filter (fun y => bit M y c = true) = S.filter (fun y => bit M y c = false) := by
      rw [← Finset.filter_not]
      exact Finset.filter_congr (fun y _ => by simp)
    rw [this]; exact hB
  · have hsd : S \ S.filter (fun y => bit M y c = true) = S.filter (fun y => bit M y c = false) := by
      rw [← Finset.filter_not]
      exact Finset.filter_congr (fun y _ => by simp)
    have hcr : crossing (S.filter (fun y => bit M y c = true)) F =
        F.filter (fun e => bit M (.inl e.1) c ≠ bit M (.inr e.2) c) := by
      unfold crossing
      refine Finset.filter_congr (fun e he => ?_)
      have h := hin e he
      simp only [Finset.mem_filter, h.1, h.2, true_and]
      cases bit M (.inl e.1) c <;> cases bit M (.inr e.2) c <;> simp
    rw [hcr, hsd]
    exact hc

lemma K_eq_of_xe {e : α × β} (h : xe M e = 0) : K M (.inl e.1) = K M (.inr e.2) := by
  unfold xe at h; omega

/-- Edges with `xe = 0` only. -/
theorem level0 (hP : IsInducedPartition E M) :
    ∀ S F, (F ⊆ E ∧ ∀ e ∈ F, xe M e = 0) → Inside S F →
      F.sum (fun e => pf (xe M e)) ≤ pot 0 S.card := by
  refine pot_induction 0 le_rfl _ (fun S F => F ⊆ E ∧ ∀ e ∈ F, xe M e = 0) ?_ ?_
  · intro S F S' hG _
    exact ⟨(restrict_subset S' F).trans hG.1, fun e he => hG.2 e (restrict_subset S' F he)⟩
  · intro S F hG hin hne
    right
    by_cases hK : ∀ y ∈ S, ∀ z ∈ S, K M y = K M z
    · have hcov := cov_le (M := M) S 0 (fun y hy z hz _ _ => by rw [hK y hy z hz]; simp)
      have hslack : 0 ≤ (S.card : ℝ) * ∑ e ∈ F, (1 - (2 - (xe M e : ℝ)) * pf (xe M e)) :=
        mul_nonneg (by positivity) (Finset.sum_nonneg (fun e _ => slack_nonneg _))
      obtain ⟨c, hA, hB, hc⟩ := exists_good_coord hP hG.1 hin hne (fun e => pf (xe M e))
        (by rw [mul_zero] at hcov; linarith)
      exact coord_cut hin _ c hA hB hc
    · push Not at hK
      obtain ⟨y, hy, z, hz, hyz⟩ := hK
      refine ⟨S.filter (fun x => K M x = K M y), Finset.filter_subset _ _,
        Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩,
        Finset.card_pos.mpr ⟨z, Finset.mem_sdiff.mpr ⟨hz, fun h => hyz (Finset.mem_filter.mp h).2.symm⟩⟩, ?_⟩
      have hcr : crossing (S.filter (fun x => K M x = K M y)) F = ∅ := by
        unfold crossing
        rw [Finset.filter_eq_empty_iff]
        intro e he
        have h := hin e he
        have hk := K_eq_of_xe (hG.2 e he)
        simp only [Finset.mem_filter, h.1, h.2, true_and, hk, not_not]
      rw [hcr, Finset.sum_empty]
      exact div_nonneg (Hn_nonneg _ _) (by have := log_pos (by norm_num : (1 : ℝ) < 2); linarith)

/-- Inside a band of width eight. -/
theorem levelB (hP : IsInducedPartition E M) :
    ∀ S F, (F ⊆ E ∧ ∀ y ∈ S, ∀ z ∈ S, K M y ≤ K M z + 7) → Inside S F →
      F.sum (fun e => pf (xe M e)) ≤ pot (21 / 2) S.card := by
  refine pot_induction (21 / 2) (by norm_num) _
    (fun S F => F ⊆ E ∧ ∀ y ∈ S, ∀ z ∈ S, K M y ≤ K M z + 7) ?_ ?_
  · intro S F S' hG hS'
    exact ⟨(restrict_subset S' F).trans hG.1, fun y hy z hz => hG.2 y (hS' hy) z (hS' hz)⟩
  · intro S F hG hin hne
    set F1 := F.filter (fun e => xe M e ≠ 0)
    have hsplitF : ∀ g : α × β → ℝ, F.sum g = (F.filter (fun e => xe M e = 0)).sum g + F1.sum g :=
      fun g => by
        rw [← Finset.sum_filter_add_sum_filter_not F (fun e => xe M e = 0)]
    by_cases hbig : 49 * S.card ≤ 4 * F1.card
    · right
      -- the covariance is paid by the slack of the edges with `xe ≠ 0`
      have hcov := cov_le (M := M) S 7 (fun y hy z hz _ _ => by
        have := hG.2 y hy z hz; exact_mod_cast this)
      have hnl : (nLeft S : ℝ) ≤ S.card := by
        unfold nLeft; exact_mod_cast Finset.card_filter_le _ _
      have hslack1 : (F1.card : ℝ) * (1 / 7) ≤
          ∑ e ∈ F1, (1 - (2 - (xe M e : ℝ)) * pf (xe M e)) := by
        have := Finset.card_nsmul_le_sum F1 (fun e => 1 - (2 - (xe M e : ℝ)) * pf (xe M e)) (1 / 7)
          (fun e he => slack_pos (Finset.mem_filter.mp he).2)
        simpa [nsmul_eq_mul] using this
      have hslack0 : 0 ≤ ∑ e ∈ F.filter (fun e => xe M e = 0),
          (1 - (2 - (xe M e : ℝ)) * pf (xe M e)) :=
        Finset.sum_nonneg (fun e _ => slack_nonneg _)
      have hbig' : (49 : ℝ) * S.card ≤ 4 * F1.card := by exact_mod_cast hbig
      have hN : (0 : ℝ) ≤ S.card := by positivity
      have hcond : (S.card : ℝ) * KL M S - nLeft S * KS M S ≤
          S.card * ∑ e ∈ F, (1 - (2 - (xe M e : ℝ)) * pf (xe M e)) := by
        rw [hsplitF]
        have h4 : 4 * ((nLeft S : ℝ) * (S.card - nLeft S)) ≤ (S.card : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((S.card : ℝ) - 2 * nLeft S)]
        nlinarith
      obtain ⟨c, hA, hB, hc⟩ := exists_good_coord hP hG.1 hin hne (fun e => pf (xe M e)) hcond
      exact coord_cut hin _ c hA hB hc
    · left
      push Not at hbig
      rw [hsplitF]
      have h0 := level0 hP S (F.filter (fun e => xe M e = 0))
        ⟨(Finset.filter_subset _ _).trans hG.1, fun e he => (Finset.mem_filter.mp he).2⟩
        (fun e he => hin e (Finset.mem_filter.mp he).1)
      have h1 : F1.sum (fun e => pf (xe M e)) ≤ F1.card * (6 / 7) := by
        have := Finset.sum_le_card_nsmul F1 (fun e => pf (xe M e)) (6 / 7) (fun e _ => pf_le _)
        simpa [nsmul_eq_mul] using this
      have hbig' : (4 : ℝ) * F1.card < 49 * S.card := by exact_mod_cast hbig
      have hp : pot (21 / 2) S.card = pot 0 S.card + 21 / 2 * S.card := by unfold pot; ring
      rw [hp]
      nlinarith

end InducedMatchingCovers
