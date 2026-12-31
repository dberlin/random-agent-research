module

public import CapDensity

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open Finset MeasureTheory
variable {α : Type} [Fintype α] {n : ℕ}

/-- One upper allocation for *every* nonnegative statistic on cells.
    No point is assigned to a zero-mass cell. -/
structure Allocation (w : α → ℝ) (n : ℕ) where
  cell : Fin n → α
  pos : ∀ i, 0 < w (cell i)
  charge : ∀ f : α → ℝ, (∀ a, 0 ≤ f a) →
    (∑ i, f (cell i)) ≤ ((n:ℝ)+Fintype.card α) * ∑ a, w a * f a

theorem allocate (w : α → ℝ) (hw : ∀ a, 0 ≤ w a) (hs : ∑ a, w a = 1) (n : ℕ) :
    Nonempty (Allocation w n) := by
  classical
  let N := (n:ℝ)+Fintype.card α
  let count (a : α) := ⌊N*w a⌋₊
  let Slot := Σ a, Fin (count a)
  have cap : Fintype.card (Fin n) ≤ Fintype.card Slot := by
    have h := sum_le_sum (s:=univ) fun a _ => (Nat.lt_floor_add_one (N*w a)).le
    rw [← mul_sum,hs,mul_one,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
    have hn : (n:ℝ) ≤ ∑ a, (count a:ℝ) := by
      unfold count
      exact le_of_add_le_add_right h
    simp only [Slot,Fintype.card_fin,Fintype.card_sigma]
    exact_mod_cast hn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
  refine ⟨⟨fun i => (e i).1,?_,?_⟩⟩
  · intro i
    have h : 0 < count (e i).1 := Nat.zero_lt_of_lt (e i).2.isLt
    by_contra! hz
    simp [count,le_antisymm hz (hw _)] at h
  intro f hf
  let g (p : Slot) := f p.1
  have hl : (∑ i, g (e i)) ≤ ∑ p, g p := by
    rw [← sum_map univ e g]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => hf p.1
  refine hl.trans ?_
  rw [Fintype.sum_sigma,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [g,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (mul_nonneg (by unfold N; positivity) (hw a))) (hf a)

end PachSelection.LiftBound.Cap
