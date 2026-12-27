module

public import FormulaComposition.EntropyRoute
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real FormulaComposition.Count
open scoped Classical
noncomputable section

variable {Ω α β ι : Type} [Fintype ι] [Nonempty ι]
    {s : Finset Ω} {X Y : Ω → Row ι} {C : Ω → Mask ι} {U : Ω → Part ι}

theorem heavy_count (hu : ∀ x ∈ s, ¬Light (U x)) :
    volume s ι / 1000 ≤ ∑ x ∈ s, known (U x) := by
  have hx (x) (h : x ∈ s) : (Fintype.card ι : ℝ) / 1000 ≤ known (U x) := by
    have hh := (lt_of_not_ge (hu x h)).le
    rw [prob_card,le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)] at hh
    unfold known; linarith
  have hh := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at hh
  unfold volume; linarith

theorem heavy_cost (h : Large ι) (hc : ∀ x ∈ s, Ground (C x) (X x) (U x))
    (hu : ∀ x ∈ s, ¬Light (U x)) :
    cost s C X ≤ (log 2 - 1/2000) * volume s ι := by
  have hp := cert_price s C X U (n := 10^220) (by norm_num) (under_300 (by norm_num)) h (fun x hx => (hc x hx).1)
  have hi := H_known s X U id (fun x hx => (hc x hx).1.accurate)
  have hh := cost_chain s C U X
  have hm := mul_le_mul_of_nonneg_right (heavy_count hu) (log_pos (show (1:ℝ) < 2 by norm_num)).le
  have hl := mul_le_mul_of_nonneg_right log_two_gt_d9.le (volume_nn s ι)
  simp only [id_eq] at hi
  unfold cost at *
  unfold volume at *
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s.card) (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]

structure Rich (s : Finset Ω) (X Y : Ω → Row ι) : Prop where
  pos : s.Nonempty
  inj : Knows s (join X Y) id
  size : (2 * log 2 - 1/10^11) * volume s ι ≤ total s

def Small (s : Finset Ω) (ι : Type) [Fintype ι] (a : Ω → α) :=
  H s a ≤ (log 2 + 3/10^10) * volume s ι

omit [Nonempty ι] in
theorem Rich.swap (h : Rich s X Y) : Rich s Y X := ⟨h.pos,turn h.inj,h.size⟩

theorem Rich.single (h : Rich s X Y) {a : Ω → α} (ha : Small s ι a)
    (hx : cost s a X ≤ (log 2 - 1/2000) * volume s ι) (hy : cheap s a Y) : False := by
  unfold Small cheap at *
  linarith [cost_total h.inj a,h.size,volume_pos ι h.pos]

theorem Rich.conflict (h : Rich s X Y) {a : Ω → α} {b : Ω → β}
    (ha : Small s ι a) (hb : Small s ι b)
    (hx : cost s a X ≤ (log 2 - 1/2000) * volume s ι) (hp : cheap s b X)
    (hy : cheap s (join a b) Y) : False := by
  unfold Small cheap at *
  linarith [cost_pair h.inj a b,row_floor h.inj,h.size,volume_pos ι h.pos]

theorem Rich.duplicate (h : Rich s X Y) {a : Ω → α} {b : Ω → β}
    (ha : Small s ι a) (hb : Small s ι b)
    (hx : cost s a X ≤ 23/100 * volume s ι) (hp : cost s b X ≤ 23/100 * volume s ι)
    (hy : cost s (join a b) Y ≤ 1/1000 * volume s ι) : False := by
  have hl := mul_le_mul_of_nonneg_right log_two_gt_d9.le (volume_pos ι h.pos).le
  unfold Small at *
  linarith [cost_pair h.inj a b,row_floor h.inj,h.size,volume_pos ι h.pos]

theorem Rich.copy (h : Rich s X Y) {a : Ω → α} {b : Ω → β}
    (ha : Small s ι a) (hb : Small s ι b)
    (hx : cheap s a X) (hp : cheap s b X)
    (hy : cost s (join a b) Y ≤ 23/100 * volume s ι) : False := by
  have hl := mul_le_mul_of_nonneg_right log_two_gt_d9.le (volume_pos ι h.pos).le
  unfold Small cheap at *
  linarith [cost_pair h.inj a b,row_floor h.inj,h.size,volume_pos ι h.pos]

theorem Rich.full (h : Rich s X Y) {a : Ω → α} (ha : Small s ι a)
    (hx : cost s a X ≤ 23/100 * volume s ι) (hy : cost s a Y ≤ 23/100 * volume s ι) : False := by
  have hl := mul_le_mul_of_nonneg_right log_two_gt_d9.le (volume_pos ι h.pos).le
  unfold Small at *
  linarith [cost_total h.inj a,h.size,volume_pos ι h.pos]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.Rich.conflict
