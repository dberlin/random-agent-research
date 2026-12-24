module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
namespace PartialComposition
open Finset

variable {G : Type*} {A : G → Type*} [Fintype G] [∀ g, Fintype (A g)]
  (x v : ∀ g, A g → ℝ)

private def Best (p : ℝ) (s : ∀ g, A g) : Prop :=
  ∀ g a, v g a - p * x g a ≤ v g (s g) - p * x g (s g)

/-- At the first price at which a cheaper option ties, switch just that class.
The price need not increase strictly, even when the total cost decreases. -/
private theorem priceDrop {p : ℝ} {s : ∀ g, A g} {q : ℝ}
    (hgap : ∀ g a b, x g a - x g b ≤ q)
    (hs : Best x v p s) (hcheap : ∃ g a, x g a < x g (s g)) :
    ∃ t ≥ p, ∃ r : ∀ g, A g, Best x v t r ∧
      (∑ g, x g (r g)) < (∑ g, x g (s g)) ∧
      (∑ g, x g (s g)) - (∑ g, x g (r g)) ≤ q := by
  classical
  let cheaper := univ.filter fun z : Σ g, A g => x z.1 z.2 < x z.1 (s z.1)
  let ratio (z : Σ g, A g) := (v z.1 (s z.1) - v z.1 z.2) /
    (x z.1 (s z.1) - x z.1 z.2)
  have hn : cheaper.Nonempty := by
    obtain ⟨g, a, h⟩ := hcheap
    exact ⟨⟨g, a⟩, mem_filter.mpr ⟨mem_univ _, h⟩⟩
  obtain ⟨⟨i, b⟩, hib, hmin⟩ := exists_min_image cheaper ratio hn
  have hb : x i b < x i (s i) := (mem_filter.mp hib).2
  let t := ratio ⟨i, b⟩
  have ht : p ≤ t := by
    apply (le_div_iff₀ (sub_pos.mpr hb)).mpr
    linarith only [hs i b]
  have hold : Best x v t s := by
    intro g a
    by_cases ha : x g a < x g (s g)
    · have h : t ≤ (v g (s g) - v g a) / (x g (s g) - x g a) :=
        hmin ⟨g, a⟩ (mem_filter.mpr ⟨mem_univ _, ha⟩)
      linarith only [(le_div_iff₀ (sub_pos.mpr ha)).mp h]
    · linarith only [hs g a, mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (le_of_not_gt ha))]
  let r := Function.update s i b
  have hr : r i = b := Function.update_self _ _ _
  have hrest (g) (hg : g ≠ i) : r g = s g := Function.update_of_ne hg _ _
  refine ⟨t, ht, r, ?_, ?_⟩
  · intro g a
    by_cases hg : g = i
    · subst g
      have tie : v i (s i) - v i b = t * (x i (s i) - x i b) :=
        (div_eq_iff (sub_pos.mpr hb).ne').mp rfl
      rw [hr]
      linarith only [tie, hold i a]
    · rw [hrest g hg]
      exact hold g a
  · have he : (∑ g ∈ univ.erase i, x g (r g)) = ∑ g ∈ univ.erase i, x g (s g) := by
      apply sum_congr rfl
      intro g hg
      rw [hrest g (mem_erase.mp hg).1]
    have diff : (∑ g, x g (s g)) - (∑ g, x g (r g)) = x i (s i) - x i b := by
      rw [← sum_erase_add _ (fun g => x g (s g)) (mem_univ i),
        ← sum_erase_add _ (fun g => x g (r g)) (mem_univ i), he, hr, add_sub_add_left_eq_sub]
    exact ⟨sub_pos.mp (diff.symm ▸ sub_pos.mpr hb), diff.le.trans (hgap i _ _)⟩

/-- A common nonnegative price supports a feasible selection. Unless the price
is zero, the slack is strictly less than the largest allowed within-class
cost difference. Only one feasible selection is required as a starting point. -/
theorem filterPack_selection {C q : ℝ} (hgap : ∀ g a b, x g a - x g b ≤ q)
    (hfeas : ∃ r : ∀ g, A g, (∑ g, x g (r g)) ≤ C) :
    ∃ p : ℝ, 0 ≤ p ∧ ∃ s : ∀ g, A g, (∑ g, x g (s g)) ≤ C ∧
      (p = 0 ∨ C - q < ∑ g, x g (s g)) ∧
      ∀ g a, v g a - p * x g a ≤ v g (s g) - p * x g (s g) := by
  classical
  obtain ⟨r, hr⟩ := hfeas
  let cost (s : ∀ g, A g) := ∑ g, x g (s g)
  have hmax (g) : ∃ a, ∀ b, v g b ≤ v g a := by
    obtain ⟨a, _, h⟩ := exists_max_image univ (v g) ⟨r g, mem_univ _⟩
    exact ⟨a, fun b => h b (mem_univ _)⟩
  let z (g) := (hmax g).choose
  have hz : Best x v 0 z := by
    intro g a
    simpa only [zero_mul, sub_zero] using (hmax g).choose_spec a
  by_cases h : cost z ≤ C
  · exact ⟨0, le_rfl, z, h, Or.inl rfl, hz⟩
  -- Minimize over all supported overweight selections instead of iterating drops.
  let heavy := univ.filter fun s => C < cost s ∧ ∃ p ≥ 0, Best x v p s
  have hn : heavy.Nonempty :=
    ⟨z, mem_filter.mpr ⟨mem_univ _, lt_of_not_ge h, 0, le_rfl, hz⟩⟩
  obtain ⟨s, hs, hmin⟩ := exists_min_image heavy cost hn
  obtain ⟨hC, p, hp, hbest⟩ := (mem_filter.mp hs).2
  have hcheap : ∃ g a, x g a < x g (s g) := by
    by_contra! hnone
    exact hC.not_ge ((sum_le_sum fun g _ => hnone g (r g)).trans hr)
  obtain ⟨t, ht, u, hu, hlt, hdiff⟩ := priceDrop x v hgap hbest hcheap
  refine ⟨t, hp.trans ht, u, ?_, Or.inr ?_, hu⟩
  · by_contra! hover
    exact hlt.not_ge (hmin u (mem_filter.mpr ⟨mem_univ _, hover, t, hp.trans ht, hu⟩))
  · unfold cost at hC
    linarith only [hdiff, hC]

/-- Classwise packing at unit capacity. Even signed values are allowed, and
no strict inequalities on the cost bound `q` are needed. -/
theorem filterPack [∀ g, Nonempty (A g)] {q B : ℝ}
    (hx : ∀ g a, 0 ≤ x g a ∧ x g a ≤ q)
    (hzero : ∀ g, ∃ a, x g a = 0)
    (hpack : ∀ s : ∀ g, A g, (∑ g, x g (s g)) ≤ 1 → (∑ g, v g (s g)) ≤ B) :
    ∃ p : ℝ, 0 ≤ p ∧ (1 - q) * p +
      (∑ g, univ.sup' univ_nonempty (fun a => v g a - p * x g a)) ≤ B := by
  have hgap (g a b) : x g a - x g b ≤ q :=
    (sub_le_self _ (hx g b).1).trans (hx g a).2
  have hfeas : ∃ r : ∀ g, A g, (∑ g, x g (r g)) ≤ 1 := by
    refine ⟨fun g => (hzero g).choose, ?_⟩
    simp [(fun g => (hzero g).choose_spec)]
  obtain ⟨p, hp, s, hs, hfill, hbest⟩ := filterPack_selection x v hgap hfeas
  refine ⟨p, hp, ?_⟩
  have hprice : (1 - q) * p ≤ p * (∑ g, x g (s g)) := by
    rcases hfill with h | h
    · simp [h]
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left h.le hp
  calc
    _ ≤ (1 - q) * p + ∑ g, (v g (s g) - p * x g (s g)) :=
      add_le_add_right (sum_le_sum fun g _ => sup'_le _ _ fun a _ => hbest g a) _
    _ ≤ B := by
      rw [sum_sub_distrib, ← mul_sum]
      linarith only [hprice, hpack s hs]

#check filterPack_selection
#print axioms filterPack_selection
#check filterPack
#print axioms filterPack

-- Zero-slope ties: both choices give one, even the zero-cost choice.
example : ∃ t : ℝ, 0 ≤ t ∧ (1 - 3/4) * t +
    (∑ _ : Bool, univ.sup' univ_nonempty (fun a : Bool => 1 - t * (if a then 3/4 else 0))) ≤ 2 := by
  apply filterPack (A := fun _ : Bool => Bool) (fun _ a => if a then 3/4 else 0) (fun _ _ => 1)
  · intro _ a; cases a <;> norm_num
  · exact fun _ => ⟨false, rfl⟩
  · intro _ _; norm_num [show (univ : Finset Bool) = {true, false} by decide]

-- Both classes break at the same positive slope; only one paid choice fits.
example : ∃ t : ℝ, 0 ≤ t ∧ (1 - 3/4) * t +
    (∑ _ : Bool, univ.sup' univ_nonempty (fun a : Bool =>
      (if a then 1 else 0) - t * (if a then 3/4 else 0))) ≤ 1 := by
  apply filterPack (A := fun _ : Bool => Bool) (fun _ a => if a then 3/4 else 0)
    (fun _ a => if a then 1 else 0)
  · intro _ a; cases a <;> norm_num
  · exact fun _ => ⟨false, rfl⟩
  · intro s hs
    have hb : (univ : Finset Bool) = {true, false} := by decide
    rw [hb, sum_insert (by simp), sum_singleton] at hs ⊢
    cases h : s true <;> cases k : s false <;> norm_num [h, k]
    norm_num [h, k] at hs

-- No classes: the conclusion must still allow a zero budget and price.
example : ∃ p : ℝ, 0 ≤ p ∧ (1 - 1/2) * p +
    (∑ _ : Empty, univ.sup' univ_nonempty (fun _ : Unit => 1 - p * 0)) ≤ 0 := by
  apply filterPack (A := fun _ : Empty => Unit) (fun _ _ => 0) (fun _ _ => 1)
  · intro g; cases g
  · intro g; cases g
  · intro _ _; simp

end PartialComposition
