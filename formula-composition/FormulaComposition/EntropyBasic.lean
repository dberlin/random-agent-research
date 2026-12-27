module

public import FormulaComposition.CountSeven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy

open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β γ : Type}

/-- Entropy in nats multiplied by the size of the sample set. This convention
also works for the empty parts of a partition. -/
def H (s : Finset Ω) (f : Ω → α) :=
  ∑ x ∈ s, (log s.card - log (fiber s f (f x)).card)

def total (s : Finset Ω) := (s.card : ℝ) * log s.card

def join (f : Ω → α) (g : Ω → β) (x : Ω) := (f x, g x)

def Knows (s : Finset Ω) (f : Ω → α) (g : Ω → β) :=
  ∀ x ∈ s, ∀ y ∈ s, f x = f y → g x = g y

variable {s : Finset Ω} {f : Ω → α} {g : Ω → β} {k : Ω → γ}

theorem Knows.trans (h : Knows s f g) (h' : Knows s g k) : Knows s f k :=
  fun x hx y hy he => h' x hx y hy (h x hx y hy he)

theorem Knows.both (h : Knows s f g) (h' : Knows s f k) : Knows s f (join g k) :=
  fun x hx y hy he => Prod.ext (h x hx y hy he) (h' x hx y hy he)

theorem Knows.mono {t : Finset Ω} (h : Knows s f g) (ht : t ⊆ s) : Knows t f g :=
  fun x hx y hy => h x (ht hx) y (ht hy)

theorem fpos {x : Ω} (f : Ω → α) (hx : x ∈ s) : 0 < ((fiber s f (f x)).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, mem_fiber.mpr ⟨hx,rfl⟩⟩)

theorem Knows.le (h : Knows s f g) : H s g ≤ H s f := by
  apply sum_le_sum
  intro x hx
  apply sub_le_sub_left
  apply log_le_log (fpos f hx)
  exact Nat.cast_le.mpr (card_le_card fun y hy => mem_fiber.mpr
    ⟨(mem_fiber.mp hy).1, h y (mem_fiber.mp hy).1 x hx (mem_fiber.mp hy).2⟩)

theorem H_id (s : Finset Ω) : H s id = total s := by
  have hh (x) (hx : x ∈ s) : fiber s id x = {x} := by ext y; simp [mem_fiber]; grind
  unfold H total
  simp only [id_eq]
  rw [sum_congr rfl (g := fun _ => log s.card) (fun x hx => by simp [hh x hx])]
  simp

theorem H_le_total (s : Finset Ω) (f : Ω → α) : H s f ≤ total s := by
  rw [← H_id]; exact Knows.le (fun _ _ _ _ he => congrArg f he)

theorem Knows.inj (h : Knows s f id) : total s ≤ H s f := (H_id s).symm.le.trans h.le

theorem sum_fibers (s : Finset Ω) (f : Ω → α) (w : Ω → ℝ) :
    ∑ a ∈ s.image f, ∑ x ∈ fiber s f a, w x = ∑ x ∈ s, w x := by
  exact sum_fiberwise_of_maps_to (fun x hx => mem_image_of_mem f hx) w

theorem mass (s : Finset Ω) (f : Ω → α) (w : α → ℝ) :
    ∑ x ∈ s, w (f x) = ∑ a ∈ s.image f, (fiber s f a).card * w a := by
  rw [← sum_fibers s f (fun x => w (f x))]
  apply sum_congr rfl
  intro a _
  rw [sum_congr rfl (g := fun _ => w a) (fun x hx => congrArg w (mem_fiber.mp hx).2)]
  simp

theorem fiber_mass (s : Finset Ω) (f : Ω → α) :
    ∑ a ∈ s.image f, ((fiber s f a).card : ℝ) = s.card := by simpa using (mass s f (fun _ => 1)).symm

/-- A finite code bound, retaining the missing mass of unused codewords. -/
theorem gibbs (s : Finset Ω) (f : Ω → α) (w : α → ℝ) (hw : ∀ x ∈ s, 0 < w (f x)) :
    H s f + s.card * (1 - ∑ a ∈ s.image f, w a) ≤ ∑ x ∈ s, -log (w (f x)) := by
  have aux : ∀ x ∈ s, log s.card - log (fiber s f (f x)).card + 1 ≤
      -log (w (f x)) + s.card * (w (f x) / (fiber s f (f x)).card) := by
    intro x hx
    have h := hw x hx
    have hp := fpos f hx
    have hs : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨x,hx⟩)
    have hh := log_le_sub_one_of_pos (mul_pos hs (div_pos h hp))
    rw [log_mul hs.ne' (div_pos h hp).ne', log_div h.ne' hp.ne'] at hh
    linarith
  have hi := sum_le_sum aux
  have he : ∑ x ∈ s, w (f x) / (fiber s f (f x)).card = ∑ a ∈ s.image f, w a := by
    rw [mass s f (fun a => w a / (fiber s f a).card)]
    apply sum_congr rfl
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mul_div_cancel₀ _ (fpos f hx).ne'
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, he, sum_const, nsmul_eq_mul] at hi
  unfold H; linarith

theorem H_range (s : Finset Ω) (f : Ω → α) (t : Finset α) (ht : ∀ x ∈ s, f x ∈ t) :
    H s f ≤ s.card * log t.card := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · simp [H]
  have hp : 0 < (t.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨_,ht x hx⟩)
  have h := gibbs s f (fun _ => (t.card : ℝ)⁻¹) (by intros; positivity)
  simp only [sum_const, nsmul_eq_mul, log_inv, neg_neg] at h
  have hi : (s.image f).card ≤ t.card := card_le_card (image_subset_iff.mpr ht)
  have hh : ((s.image f).card : ℝ) * (t.card : ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hp, one_mul]; exact_mod_cast hi
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hh))) h

theorem H_card [Fintype α] (s : Finset Ω) (f : Ω → α) : H s f ≤ s.card * log (Fintype.card α) := by
  simpa only [card_univ] using H_range s f univ (fun _ _ => mem_univ _)

theorem chain (s : Finset Ω) (f : Ω → α) (g : Ω → β) :
    H s (join f g) = H s f + ∑ a ∈ s.image f, H (fiber s f a) g := by
  have he (a : α) : H (fiber s f a) g = ∑ x ∈ fiber s f a,
      (log (fiber s f (f x)).card - log (fiber s (join f g) (join f g x)).card) := by
    apply sum_congr rfl
    intro x hx
    obtain ⟨_,rfl⟩ := mem_fiber.mp hx
    rw [show fiber (fiber s f (f x)) g (g x) = fiber s (join f g) (join f g x) by
      ext y; simp [mem_fiber,join,and_assoc]]
  simp_rw [he]
  rw [sum_fibers]; unfold H; rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem chain_total (s : Finset Ω) (f : Ω → α) :
    total s = H s f + ∑ a ∈ s.image f, total (fiber s f a) := by
  have h : Knows s (join f id) id := fun _ _ _ _ he => congrArg Prod.snd he
  have hh := le_antisymm (H_le_total s (join f id)) h.inj
  rw [← hh, chain]; simp_rw [H_id]

/-- If values in `p` and `q` never appear together, the product of their
frequencies lower-bounds mutual information (in nats). -/
theorem disjoint_gain (s : Finset Ω) (f : Ω → α) (g : Ω → β)
    (p : α → Prop) (q : β → Prop) (h : ∀ x ∈ s, p (f x) → ¬q (g x)) :
    H s (join f g) + ((s.filter (fun x => p (f x))).card : ℝ) *
      ((s.filter (fun x => q (g x))).card / (s.card : ℝ)) ≤ H s f + H s g := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [H]
  have hp : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  let w (a : α × β) := ((fiber s f a.1).card / (s.card : ℝ)) * ((fiber s g a.2).card / (s.card : ℝ))
  have hg := gibbs s (join f g) w (fun x hx => mul_pos (div_pos (fpos f hx) hp) (div_pos (fpos g hx) hp))
  have he : ∑ x ∈ s, -log (w (join f g x)) = H s f + H s g := by
    unfold H; rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x hx
    simp only [w, join]
    rw [log_mul (div_pos (fpos f hx) hp).ne' (div_pos (fpos g hx) hp).ne',
      log_div (fpos f hx).ne' hp.ne', log_div (fpos g hx).ne' hp.ne']; ring
  rw [he] at hg
  let _ : DecidableEq (α × β) := fun x y => Classical.propDecidable (x = y)
  let t := (s.image f).filter p ×ˢ (s.image g).filter q
  have hd : Disjoint (s.image (join f g)) t := by
    rw [disjoint_left]
    rintro _ hx hy
    obtain ⟨x,hx',rfl⟩ := mem_image.mp hx
    exact h x hx' (mem_filter.mp (mem_product.mp hy).1).2 (mem_filter.mp (mem_product.mp hy).2).2
  have ht : s.image (join f g) ∪ t ⊆ s.image f ×ˢ s.image g := by
    intro z hz
    rcases mem_union.mp hz with hz | hz
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_image_of_mem f hx, mem_image_of_mem g hx⟩
    exact mem_product.mpr ⟨(mem_filter.mp (mem_product.mp hz).1).1, (mem_filter.mp (mem_product.mp hz).2).1⟩
  have hi := sum_le_sum_of_subset_of_nonneg ht (f := w) (by intros; unfold w; positivity)
  have hm {δ : Type} (k : Ω → δ) (p : δ → Prop) :
      ∑ a ∈ (s.image k).filter p, ((fiber s k a).card : ℝ) = (s.filter fun x => p (k x)).card := by
    simpa [← sum_filter, mul_ite] using (mass s k (fun a => if p a then 1 else 0)).symm
  rw [sum_union hd] at hi
  simp only [t, w, sum_product, ← mul_sum, ← sum_div, ← sum_mul, hm, fiber_mass,
    div_self hp.ne', one_mul] at hi
  apply le_trans _ hg
  have ha := mul_le_mul_of_nonneg_left hi hp.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hp.ne'] at ha
  rw [mul_sub]
  exact add_le_add le_rfl (le_sub_iff_add_le'.mpr ha)

theorem subadd (s : Finset Ω) (f : Ω → α) (g : Ω → β) : H s (join f g) ≤ H s f + H s g := by
  simpa using disjoint_gain s f g (fun _ => False) (fun _ => False) (by simp)

end
end FormulaComposition.Entropy

#check FormulaComposition.Entropy.disjoint_gain
#print axioms FormulaComposition.Entropy.disjoint_gain
