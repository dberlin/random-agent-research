module

public import TagTransport

@[expose] public section

namespace GeodesicConsensus.Transport
open Finset
noncomputable section

variable {X : Type} [Fintype X]

/-- Successive edge flows only have to agree on the intervening state law.
The state can carry a tag across an edge or forget it at a packet boundary. -/
structure Flow (n : ℕ) (μ : ℕ → X → ℝ) (w : ℕ → X → X → ℝ) : Prop where
  initial : ∀ x, 0 ≤ μ 0 x
  nonneg : ∀ k < n, ∀ x y, 0 ≤ w k x y
  row : ∀ k < n, ∀ x, ∑ y, w k x y = μ k x
  col : ∀ k < n, ∀ y, ∑ x, w k x y = μ (k+1) y

variable {μ : ℕ → X → ℝ} {w : ℕ → X → X → ℝ} {n : ℕ}

def Supported (μ : ℕ → X → ℝ) (w : ℕ → X → X → ℝ) (n : ℕ) (p : ℕ → X) :=
  0 < μ 0 (p 0) ∧ ∀ k < n, 0 < w k (p k) (p (k+1))

lemma Flow.last (h : Flow n μ w) {p : ℕ → X} (live : Supported μ w n p) : 0 < μ n (p n) := by
  cases n with
  | zero => exact live.1
  | succ n =>
    rw [← h.col n (by omega)]
    exact (live.2 n (by omega)).trans_le (single_le_sum (fun x _ => h.nonneg n (by omega) x _) (mem_univ _))

private def expected (p g : X → ℝ) := (∑ y, p y * g y) / ∑ y, p y

private lemma charge (p g : X → ℝ) (hp : ∀ y, 0 ≤ p y) :
    (∑ y, p y) * expected p g = ∑ y, p y * g y := by
  unfold expected
  by_cases h : ∑ y, p y = 0
  · have zero (y : X) : p y = 0 := le_antisymm
      ((single_le_sum (fun x _ => hp x) (mem_univ y)).trans h.le) (hp y)
    simp [zero]
  · rw [mul_comm,div_mul_cancel₀ _ h]

private lemma average_lower {p g : X → ℝ} {a : ℝ} (hp : ∀ y, 0 ≤ p y)
    (pos : 0 < ∑ y, p y) (all : ∀ y, 0 < p y → a ≤ g y) : a ≤ expected p g := by
  apply le_of_mul_le_mul_left _ pos
  rw [charge _ _ hp,sum_mul]
  apply sum_le_sum; intro y _
  rcases (hp y).eq_or_lt with h|h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (all y h) (hp y)

/-- Average out the last move, retaining the initial penalty. No independence
or conditional distribution on the event of earlier success is used. -/
private lemma backward (h : Flow n μ w) (c : ℕ → X → X → ℝ) (u v : X → ℝ) (d : ℝ)
    (bound : ∀ p, Supported μ w n p →
      d ≤ u (p 0) + (∑ k ∈ range n, c k (p k) (p (k+1))) + v (p n)) :
    (∑ x, μ 0 x) * d ≤ (∑ x, μ 0 x * u x) +
      (∑ k ∈ range n, ∑ x, ∑ y, w k x y * c k x y) + ∑ y, μ n y * v y := by
  induction n generalizing v with
  | zero =>
    simp only [range_zero,sum_empty,add_zero,sum_mul,← sum_add_distrib]
    apply sum_le_sum; intro x _
    by_cases pos : 0 < μ 0 x
    · have b := bound (fun _ => x) ⟨pos,fun k hk => by omega⟩
      simp only [range_zero,sum_empty,add_zero] at b
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left b pos.le
    · have e := le_antisymm (le_of_not_gt pos) (h.initial x)
      simp [e]
  | succ n ih =>
    have prev : Flow n μ w := ⟨h.initial,fun k hk => h.nonneg k (by omega),
      fun k hk => h.row k (by omega),fun k hk => h.col k (by omega)⟩
    let f (x : X) := expected (w n x) (fun y => c n x y + v y)
    have step (p : ℕ → X) (live : Supported μ w n p) :
        d ≤ u (p 0) + (∑ k ∈ range n, c k (p k) (p (k+1))) + f (p n) := by
      apply sub_le_iff_le_add'.mp
      apply average_lower (h.nonneg n (by omega) (p n))
      · rw [h.row n (by omega)]; exact prev.last live
      intro y hy
      let q := fun i => if i ≤ n then p i else y
      have same (i) (hi : i ≤ n) : q i = p i := by simp [q,hi]
      have final : q (n+1) = y := by simp [q]
      have ext : Supported μ w (n+1) q := by
        constructor
        · rw [same 0 (by omega)]; exact live.1
        intro k hk
        by_cases eq : k = n
        · rw [eq,same n le_rfl,final]; exact hy
        · rw [same k (by omega),same (k+1) (by omega)]
          exact live.2 k (by omega)
      have eq : ∑ k ∈ range n, c k (q k) (q (k+1)) = ∑ k ∈ range n, c k (p k) (p (k+1)) := by
        apply sum_congr rfl; intro k hk; have := mem_range.mp hk
        rw [same k (by omega),same (k+1) (by omega)]
      have b := bound q ext
      rw [sum_range_succ,eq,same 0 (by omega),same n le_rfl,final] at b
      linarith
    have cost : ∑ x, μ n x * f x = (∑ x, ∑ y, w n x y * c n x y) + ∑ y, μ (n+1) y * v y := by
      calc
        _ = ∑ x, ∑ y, w n x y * (c n x y + v y) := by
          apply sum_congr rfl; intro x _
          rw [← h.row n (by omega)]
          exact charge _ _ (h.nonneg n (by omega) x)
        _ = _ := by
          simp only [mul_add,sum_add_distrib]
          congr 1
          rw [sum_comm]
          simp only [← sum_mul,h.col n (by omega)]
    have b := ih prev f step
    rw [cost] at b
    rw [sum_range_succ]
    linarith

/-- Retain a continuation price at the terminal state. The two expectations
can be joined to adjacent flows without choosing a common path in advance. -/
theorem Flow.transfer (h : Flow n μ w) (c : ℕ → X → X → ℝ) (u f g : X → ℝ)
    (bound : ∀ p, Supported μ w n p →
      f (p 0) ≤ u (p 0) + (∑ k ∈ range n, c k (p k) (p (k+1))) + g (p n)) :
    (∑ x, μ 0 x * f x) ≤ (∑ x, μ 0 x * u x) +
      (∑ k ∈ range n, ∑ x, ∑ y, w k x y * c k x y) + ∑ y, μ n y * g y := by
  have b := backward h c (fun x => u x - f x) g 0 (by
    intro p live
    linarith only [bound p live])
  simp only [mul_zero,mul_sub,sum_sub_distrib] at b
  linarith only [b]

/-- A physical deficit bounded on each supported order is bounded by the
unconditional charge of the initial state and all consecutive transitions. -/
theorem Flow.bill (h : Flow n μ w) (unit : ∑ x, μ 0 x = 1) (c : ℕ → X → X → ℝ)
    (u : X → ℝ) (d : ℝ) (bound : ∀ p, Supported μ w n p →
      d ≤ u (p 0) + ∑ k ∈ range n, c k (p k) (p (k+1))) :
    d ≤ (∑ x, μ 0 x * u x) + ∑ k ∈ range n, ∑ x, ∑ y, w k x y * c k x y := by
  have b := backward h c u (fun _ => 0) d (by simpa using bound)
  simpa [unit] using b

end
end GeodesicConsensus.Transport
