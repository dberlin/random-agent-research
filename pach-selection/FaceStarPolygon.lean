module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.Orthant.Star
open Set

/-- Convexity of a two-variable sublevel set. -/
def ClosedChord (H : ℝ → ℝ → Prop) :=
  ∀ ⦃x y z t a b : ℝ⦄, H x y → H z t → 0 ≤ a → 0 ≤ b → a+b = 1 → H (a*x+b*z) (a*y+b*t)

variable {H : ℝ → ℝ → Prop} {s t x y : ℝ}

lemma ClosedChord.between (h : ClosedChord H)
    (hx : H x y) {z w : ℝ} (hz : H z w) {u v : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hs : x+u*(z-x) = s) (ht : y+u*(w-y) = v) : H s v := by
  convert h hx hz (sub_nonneg.mpr hu.2) hu.1 (by ring) using 1 <;> linarith only [hs,ht]

lemma ClosedChord.axis (h : ClosedChord H) (h₀ : H 0 0)
    {a b : ℝ} (hp : H a b) (ht : t ∈ Icc (0:ℝ) 1) : H (t*a) (t*b) :=
  h.between h₀ hp ht (by ring) (by ring)

lemma ClosedChord.diagonal (h : ClosedChord H) (ha : H s t) (hb : H t s)
    (hx : s ≤ x) (hx' : x ≤ t) (he : x+y = s+t) : H x y := by
  rcases (hx.trans hx').eq_or_lt with he'|he'
  · rwa [show x = s by linarith only [hx,hx',he'],show y = t by linarith only [hx,hx',he',he]]
  have hp := sub_pos.mpr he'
  have hu : (x-s)/(t-s) ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hx) hp.le,(div_le_one hp).mpr (by linarith only [hx'])⟩
  have hm := div_mul_cancel₀ (x-s) hp.ne'
  exact h.between ha hb hu (by linarith only [hm]) (by linarith only [hm,he])

/-- A positive pair bounded by `1` and sum bounded by `1+v`. No
assumption that the original sum cap was at least one is needed. -/
theorem polygon (h : ClosedChord H) (h₀ : H 0 0) (h₁ : H 1 0) (h₂ : H 0 1)
    (h₃ : H 1 t) (h₄ : H t 1) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (hs : x+y ≤ 1+t) : H x y := by
  rcases le_total (x+y) 1 with ht|ht
  · have hu : x+y ∈ Icc (0:ℝ) 1 := ⟨add_nonneg hx.1 hy.1,ht⟩
    have ha := h.axis h₀ h₂ hu
    have hb := h.axis h₀ h₁ hu
    simp only [mul_zero,mul_one] at ha hb
    exact h.diagonal ha hb hx.1 (le_add_of_nonneg_right hy.1) (by ring)
  let d := x+y-1
  have hd : 0 ≤ d := sub_nonneg.mpr ht
  have he : d ≤ t := sub_le_iff_le_add'.mpr hs
  have hp : H d 1 ∧ H 1 d := by
    rcases (hd.trans he).eq_or_lt with h'|h'
    · rw [show d = 0 by linarith only [hd,he,h']]; exact ⟨h₂,h₁⟩
    have hu : d/t ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hd h'.le,(div_le_one h').mpr he⟩
    have hh : 0+d/t*(t-0) = d := by rw [sub_zero,zero_add,div_mul_cancel₀ _ h'.ne']
    exact ⟨h.between h₂ h₄ hu hh (by ring),h.between h₁ h₃ hu (by ring) hh⟩
  exact h.diagonal hp.1 hp.2 (by unfold d; linarith only [hy.2]) hx.2 (by unfold d; ring)

end PachSelection.Orthant.Star
