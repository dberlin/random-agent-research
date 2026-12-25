module
public import WeightedDelay

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted.Delay
open Finset Port

variable {I : Type} [Fintype I] (A : Mirror I) (r : I → ℕ) (hr : ∀ i, 0 < r i) (t : I → ℝ)

def response (s : Bool) (v : I → ℝ) (j : ℕ) :=
  ∑ i, ∑ k ∈ window (r i) j, checkPort s (t i) (v i) (emitted A r hr t i k)

theorem response_zero (s : Bool) (v : I → ℝ) : response A r hr t s v 0 = 0 := by
  simp [response, window]

variable (iso : ∀ u v, dot (A u) (A v) = dot u v)
include iso

private theorem step_signal (s : Bool) (v : I → ℝ)
    (eig : A (test s t v) = sgn s • test s t v) (z : ℝ) (u : I → Cell) :
    (step A t z u).1 + (∑ i, checkPort s (t i) (v i) ((step A t z u).2 i)) =
      sgn s * z + ∑ i, checkPort s (t i) (v i) (u i) := by
  have h := iso (enter t z u) (test s t v)
  rw [eig] at h
  have ht (i : I) : checkPort s (t i) (v i) (turn (t i) (u i)) =
      sgn s * checkPort s (t i) (v i) (u i) :=
    testLink_D s (t i) (u i).a (u i).b (u i).c (u i).d (v i)
  have hi (i : I) : checkPort s (t i) (v i) (u i) =
      sgn s * checkPort s (t i) (v i) (turn (t i) (u i)) := by
    rw [ht, ← mul_assoc, ← sq, sgn_sq, one_mul]
  conv_rhs => arg 2; enter [2, i]; rw [hi i]
  cases s <;>
    simp [dot, test, pack, sgn, Pi.smul_apply, smul_eq_mul, step, checkPort, testLink,
      link, sum_add_distrib, sum_neg_distrib, mul_add, enter] at h ⊢ <;>
    linarith only [h]

theorem signal (s : Bool) (v : I → ℝ) (eig : A (test s t v) = sgn s • test s t v) (j : ℕ) :
    scalar A r hr t (j+1) + response A r hr t s v (j+1) =
      sgn s * scalar A r hr t j + response A r hr t s v j := by
  have h := step_signal A t iso s v eig (scalar A r hr t j) (oldest A r hr t j)
  rw [← recurrence] at h
  unfold response
  rw [window_update A r hr t j (fun i => checkPort s (t i) (v i)) (by
    intro i; cases s <;> simp [checkPort, testLink, link, show (0 : Cell) = ⟨0,0,0,0⟩ from rfl])]
  linarith only [h]

#check response
#check response_zero
#print axioms response_zero
#check signal
#print axioms signal
end PartialComposition.Weighted.Delay
