module
public import Mask

@[expose] public section

namespace CriticalOverlap
noncomputable section
open Finset
open scoped Classical

variable {X Y : Type} [Fintype X] [DecidableEq Y]

/-- Mass in the observation fiber with score no larger than the actual score. -/
def lowerCell (w : X → ℝ) (f : X → Y) (L : X → ℝ) (x : X) :=
  ∑ y, if f y = f x ∧ L y ≤ L x then w y else 0

private lemma sum_le_lowerCell (w : X → ℝ) (hw : ∀ x, 0 < w x) (f : X → Y)
    (L : X → ℝ) (x : X) (s : Finset X) (hs : ∀ y ∈ s, f y = f x ∧ L y ≤ L x) :
    ∑ y ∈ s, w y ≤ lowerCell w f L x := by
  rw [lowerCell, ← sum_filter]
  exact sum_le_sum_of_subset_of_nonneg
    (fun y hy => mem_filter.mpr ⟨mem_univ y, hs y hy⟩) (fun y _ _ => (hw y).le)

lemma lowerCell_pos (w : X → ℝ) (hw : ∀ x, 0 < w x) (f : X → Y) (L : X → ℝ) (x : X) :
    0 < lowerCell w f L x := by
  apply lt_of_lt_of_le _ (sum_le_lowerCell w hw f L x {x} (by simp))
  simpa using hw x

/-- Increment of the potential `t log t` when adding an atom of mass `b`. -/
private lemma potential_step {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    (a + b) * Real.log (a + b) ≤ a * Real.log a + b * Real.log (a + b) + b := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using hb.le
  have ht := add_pos h hb
  have hl := Real.log_le_sub_one_of_pos (div_pos ht h)
  rw [Real.log_div ht.ne' h.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl h.le
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ h.ne'] at hm
  linarith only [hm]

/-- Peel off a maximal score. Ties are harmless because the lower cell includes them all. -/
private lemma fiber_potential (w : X → ℝ) (hw : ∀ x, 0 < w x) (f : X → Y) (L : X → ℝ)
    (a : Y) (s : Finset X) (hs : ∀ x ∈ s, f x = a) :
    (∑ x ∈ s, w x) * Real.log (∑ x ∈ s, w x) ≤
      (∑ x ∈ s, w x * Real.log (lowerCell w f L x)) + ∑ x ∈ s, w x := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hn
    · simp
    obtain ⟨x, hx, hmax⟩ := exists_max_image s L hn
    have hi := ih (s.erase x) (erase_ssubset hx) (fun y hy => hs y (mem_of_mem_erase hy))
    have hle := sum_le_lowerCell w hw f L x s fun y hy =>
      ⟨(hs y hy).trans (hs x hx).symm, hmax y hy⟩
    have hp : 0 ≤ ∑ y ∈ s.erase x, w y := sum_nonneg fun y _ => (hw y).le
    rw [← sum_erase_add _ w hx] at hle ⊢
    rw [← sum_erase_add _ (fun y => w y * Real.log (lowerCell w f L y)) hx]
    have hl := mul_le_mul_of_nonneg_left (Real.log_le_log (add_pos_of_nonneg_of_pos hp (hw x)) hle)
      (hw x).le
    linarith only [potential_step hp (hw x), hi, hl]

/-- Restricting each fiber to scores at most the current score costs at most one nat
per unit of mass, without any normalization assumption. -/
theorem lowerCell_log (w : X → ℝ) (hw : ∀ x, 0 < w x) (f : X → Y) (L : X → ℝ) :
    (∑ x, w x * Real.log (cell w f (f x))) ≤
      (∑ x, w x * Real.log (lowerCell w f L x)) + ∑ x, w x := by
  have h : ∀ x ∈ (univ : Finset X), f x ∈ univ.image f := fun x hx => mem_image_of_mem f hx
  rw [← sum_fiberwise_of_maps_to h,
    ← sum_fiberwise_of_maps_to h (fun x => w x * Real.log (lowerCell w f L x)),
    ← sum_fiberwise_of_maps_to h w, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  refine le_trans (le_of_eq ?_) (fiber_potential w hw f L a _ fun x hx => (mem_filter.mp hx).2)
  rw [sum_mul]
  exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2, cell]

end
end CriticalOverlap
