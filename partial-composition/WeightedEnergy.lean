module
public import WeightedDelay

@[expose] public section
namespace PartialComposition.Weighted.Delay
open Finset Port

variable {I : Type} [Fintype I] (A : Mirror I) (r : I → ℕ) (hr : ∀ i, 0 < r i)
  (t : I → ℝ) (iso : ∀ u v, dot (A u) (A v) = dot u v)

include iso

private theorem step_energy (s : ℝ) (u : I → Cell) :
    (step A t s u).1 ^ 2 + (∑ i, mass (t i) ((step A t s u).2 i)) =
      s ^ 2 + ∑ i, mass (t i) (u i) := by
  have hturn (i : I) : mass (t i) (turn (t i) (u i)) = mass (t i) (u i) :=
    energy_D _ _ _ _ _
  have h := iso (enter t s u) (enter t s u)
  simp only [dot, ← sq] at h
  conv_rhs => arg 2; arg 2; ext i; rw [← hturn i]
  simp only [step, mass, energy, neg_sq, sum_add_distrib] at h ⊢
  rw [← add_assoc, ← add_assoc (s ^ 2), h]
  rfl

theorem conservation (j : ℕ) :
    (scalar A r hr t j)^2 + (∑ i, ∑ k ∈ window (r i) j,
      mass (t i) (emitted A r hr t i k)) = 1 := by
  induction j with
  | zero => simp [scalar, window]
  | succ j ih =>
    have h := step_energy A t iso (scalar A r hr t j) (oldest A r hr t j)
    rw [← recurrence A r hr t j] at h
    dsimp only at h
    rw [window_update A r hr t j (fun i => mass (t i)) (by
      intro i
      change energy (t i) 0 0 0 0 = 0
      simp [energy])]
    linarith only [h, ih]

theorem scalar_bound (ht : ∀ i, |t i| ≤ 1) (j : ℕ) : |scalar A r hr t j| ≤ 1 := by
  apply (sq_le_one_iff_abs_le_one _).mp
  rw [← conservation A r hr t iso j]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ =>
    sum_nonneg fun _ _ => energy_nonneg (ht i) _ _ _ _)

#check conservation
#print axioms conservation
#check scalar_bound
#print axioms scalar_bound
end PartialComposition.Weighted.Delay
