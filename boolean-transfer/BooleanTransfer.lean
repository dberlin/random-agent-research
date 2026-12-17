module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

namespace BooleanTransfer
open Finset

section Cubic
variable {E : Type} [Field E] [CharP E 2]

def cross (x y : E) := x^2*y + x*y^2

theorem cross_ne {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hne : x ≠ y) :
    cross x y ≠ 0 := by
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  have hxy : x + y ≠ 0 := by
    intro h
    apply hne
    calc
      x = (x+y)+y - 2*y := by ring
      _ = y := by rw [h, h2]; simp
  rw [show cross x y = x*y*(x+y) by unfold cross; ring]
  exact mul_ne_zero (mul_ne_zero hx hy) hxy

/-- The third mixed difference at any exterior point, before applying
an output functional. `u,v,w` are images under the linearized map and
`x,y,z` are images under the data embedding. -/
theorem third_difference (b p x y z u v w : E) :
    (b+x+y+z)^3*(p+u+v+w) - (b+x+y)^3*(p+u+v) - (b+x+z)^3*(p+u+w) -
    (b+y+z)^3*(p+v+w) + (b+x)^3*(p+u) + (b+y)^3*(p+v) + (b+z)^3*(p+w) - b^3*p =
      cross x y*w + cross x z*v + cross y z*u := by
  have h2 : (2 : E) = 0 := by simpa using CharP.cast_eq_zero E 2
  unfold cross
  linear_combination (3*x*y*z*(p+u+v+w) + 3*b*(x*y*w+x*z*v+y*z*u) +
    (x^2*y+x*y^2)*w + (x^2*z+x*z^2)*v + (y^2*z+y*z^2)*u) * h2
end Cubic

/-- Count incidences between seeds and independent frames. Each bad
seed annihilates at least `lo` frames; each frame is annihilated by at
most `hi` seeds. -/
theorem frame_count {S H : Type} (seeds bad : Finset S) (frames : Finset H)
    (ann : S → H → Prop) [∀ s, DecidablePred (ann s)]
    (sub : bad ⊆ seeds) (lo hi : ℕ)
    (many : ∀ s ∈ bad, lo ≤ (frames.filter (ann s)).card)
    (few : ∀ f ∈ frames, (seeds.filter fun s => ann s f).card ≤ hi) :
    bad.card * lo ≤ frames.card * hi := by
  calc
    _ = ∑ _s ∈ bad, lo := by simp
    _ ≤ ∑ s ∈ bad, ∑ f ∈ frames, if ann s f then 1 else (0 : ℕ) := by
      apply sum_le_sum
      intro s hs
      simpa using many s hs
    _ ≤ ∑ _f ∈ frames, hi := by
      rw [sum_comm]
      refine sum_le_sum fun f hf => ?_
      have incl : (bad.filter fun s => ann s f) ⊆ (seeds.filter fun s => ann s f) :=
        fun _ hs => mem_filter.mpr ⟨sub (mem_filter.mp hs).1, (mem_filter.mp hs).2⟩
      simpa using (card_le_card incl).trans (few f hf)
    _ = _ := by simp

/-- Unnormalized squared rectangle sum from upper bounds on column
correlations. The diagonal cost is `r` per column, not `r` per pair. -/
theorem rectangle {X Y : Type} [DecidableEq Y] (allRows rows : Finset X)
    (cols : Finset Y) (sub : rows ⊆ allRows) (f : X → Y → ℚ) (r e : ℚ)
    (diag : ∀ y ∈ cols, (∑ x ∈ allRows, f x y * f x y) ≤ r)
    (off : ∀ y ∈ cols, ∀ z ∈ cols, y ≠ z → (∑ x ∈ allRows, f x y * f x z) ≤ e) :
    (∑ x ∈ rows, ∑ y ∈ cols, f x y)^2 ≤
      rows.card * (cols.card * (r + (cols.card - 1 : ℚ) * e)) := by
  let g := fun x => ∑ y ∈ cols, f x y
  have energy : (∑ x ∈ allRows, g x ^ 2) ≤ cols.card * (r + (cols.card - 1 : ℚ) * e) := by
    calc
      _ = ∑ y ∈ cols, ∑ z ∈ cols, ∑ x ∈ allRows, f x y * f x z := by
        simp only [g, sq, sum_mul]
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun y _ => sum_comm
      _ ≤ ∑ _y ∈ cols, (r + (cols.card - 1 : ℚ) * e) := by
        refine sum_le_sum fun y hy => ?_
        calc
          _ ≤ ∑ z ∈ cols, ((if y = z then r-e else 0) + e) := by
            refine sum_le_sum fun z hz => ?_
            by_cases h : y = z
            · subst z; simpa using diag y hy
            · simpa [h] using off y hy z hz h
          _ = _ := by rw [sum_add_distrib]; simp [hy]; ring
      _ = _ := by simp
  have cs := sum_mul_sq_le_sq_mul_sq rows (fun _ => (1 : ℚ)) g
  have inc : (∑ x ∈ rows, g x ^ 2) ≤ ∑ x ∈ allRows, g x ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => sq_nonneg _
  have bound := (show (∑ x ∈ rows, g x)^2 ≤ rows.card * ∑ x ∈ rows, g x^2 by simpa using cs)
  exact bound.trans (mul_le_mul_of_nonneg_left (inc.trans energy) (by exact_mod_cast Nat.zero_le _))

#print axioms cross_ne
#print axioms third_difference
#print axioms frame_count
#print axioms rectangle
end BooleanTransfer
