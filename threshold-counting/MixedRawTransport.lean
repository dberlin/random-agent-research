module
public import SketchClock

@[expose] public section
namespace ThresholdCounting.Mixed.Raw
open Counted Sketch

/-- Values are identical; the new tariff is at most a factor A larger.
    In particular every branch and elimination in the old search is retained. -/
def Within {α : Type} (A : ℕ) (x y : Counted α) := x.val = y.val ∧ x.cost ≤ A*y.cost

namespace Within
variable {α β : Type} {A n : ℕ}

lemma keep (pos : 1 ≤ A) (x : Counted α) : Within A x x :=
  ⟨rfl,Nat.le_mul_of_pos_left _ pos⟩

lemma chain {x y : Counted α} {f g : α → Counted β} (h : Within A x y)
    (k : ∀ z, Within A (f z) (g z)) : Within A (x >>= f) (y >>= g) := by
  simp only [Within,bind_val,bind_cost,h.1,Nat.mul_add]
  exact ⟨(k _).1,Nat.add_le_add h.2 (k _).2⟩

lemma sum (pos : 1 ≤ A) {f g : α → Counted ℚ} (l : List α)
    (t : ∀ x ∈ l, Within A (f x) (g x)) : Within A (csum f l) (csum g l) := by
  induction l with
  | nil => exact keep pos _
  | cons a l ih =>
    rw [csum,csum]
    exact chain (t a (by simp)) fun _ =>
      chain (ih fun x h => t x (List.mem_cons_of_mem _ h)) fun _ => keep pos _

lemma retain (pos : 1 ≤ A) {f g : α → Counted Bool} (t : ∀ x, Within A (f x) (g x))
    (l : List α) : Within A (Sketch.cfilter f l) (Sketch.cfilter g l) := by
  induction l with
  | nil => exact keep pos _
  | cons a l ih =>
    rw [Sketch.cfilter,Sketch.cfilter]
    exact chain (t _) fun _ => chain ih fun _ => keep pos _

lemma levels (pos : 1 ≤ A) {f g : ℕ → (Fin n → Bool) → Counted ℚ}
    (t : ∀ j u, j ≤ n → Within A (f j u) (g j u)) (thr : ℚ) (i : ℕ) :
    Within A (csearch f thr i) (csearch g thr i) := by
  induction i with
  | zero => exact keep pos _
  | succ i ih =>
    rw [csearch,csearch]
    split
    · rename_i hi
      apply chain ih
      intro x
      apply chain (keep pos _)
      intro _
      apply retain pos
      exact fun u => chain (t _ u hi) fun _ => keep pos _
    · exact ih

/-- A bound only on the legal prefix and weight range is enough, even
    though the retained prefix lists vary with the estimated values. -/
theorem sketch (pos : 1 ≤ A) {f g : ℕ → (Fin n → Bool) → ℕ → Counted ℚ}
    (t : ∀ j u l, j ≤ n → l ≤ 2*j → Within A (f j u l) (g j u l)) (τ : ℚ) :
    Within A (csketch f τ) (csketch g τ) := by
  have mass (j) (u : Fin n → Bool) (hj : j ≤ n) : Within A (cmassEst f j u) (cmassEst g j u) := by
    unfold cmassEst
    apply sum pos
    intro l hl
    exact chain (t j u l hj (Nat.le_of_lt_succ (List.mem_range.mp hl))) fun _ => keep pos _
  unfold csketch
  exact chain (keep pos _) fun thr => chain (levels pos mass thr n) fun _ => keep pos _

end Within
end ThresholdCounting.Mixed.Raw
