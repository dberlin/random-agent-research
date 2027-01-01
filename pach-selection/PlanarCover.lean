module

public import Mathlib

@[expose] public section
noncomputable section
namespace PachSelection.OppositeThirds
open Real Set MeasureTheory

/-- The endpoints are lifted angles, not reduced modulo a turn. -/
def endpoint (α β : ℤ → ℝ) (i : ℤ) (j : ℕ) : ℝ :=
  (if j % 2 = 0 then β (i-j) else α (i-j)) + (j:ℝ)*π

lemma last_endpoint {α β : ℤ → ℝ} (period : ∀ i, β (i+3) = β i + 2*π) (i : ℤ) :
    endpoint α β i 6 = β i + 2*π := by
  have h := period (i-6)
  have g := period (i-3)
  rw [show i-6+3 = i-3 by omega] at h
  rw [show i-3+3 = i by omega] at g
  norm_num [endpoint]
  linarith only [h,g]

private lemma first_crossing (a : ℕ → ℝ) (n : ℕ) {t : ℝ} (lo : a 0 < t) (hi : t ≤ a n) :
    ∃ j < n, a j < t ∧ t ≤ a (j+1) := by
  induction n with
  | zero => exact (lo.not_ge hi).elim
  | succ n ih =>
    rcases lt_or_ge (a n) t with h|h
    · exact ⟨n,Nat.lt_succ_self n,h,hi⟩
    obtain ⟨j,hj,h₁,h₂⟩ := ih h
    exact ⟨j,Nat.lt_succ_of_lt hj,h₁,h₂⟩

/-- The third-law sectors cover one complete turn. An interval whose end
precedes its start is empty and cannot be selected by this proof. -/
theorem six_cover (α β : ℤ → ℝ) (period : ∀ i, β (i+3) = β i + 2*π) (i : ℤ) :
    Ioc (β i) (β i+2*π) ⊆ ⋃ j : Fin 6, Icc (endpoint α β i j.val) (endpoint α β i (j.val+1)) := by
  intro t ht
  have h₀ : endpoint α β i 0 < t := by simpa [endpoint] using ht.1
  have h₆ : t ≤ endpoint α β i 6 := by rw [last_endpoint period]; exact ht.2
  obtain ⟨j,hj,h₁,h₂⟩ := first_crossing _ 6 h₀ h₆
  exact mem_iUnion.mpr ⟨⟨j,hj⟩,h₁.le,h₂⟩

/-- A probability law on lifted directions, including atoms on cuts.
No positive mass is required on a backward step. -/
theorem sixth (α β : ℤ → ℝ) (period : ∀ i, β (i+3) = β i + 2*π) (i : ℤ)
    (μ : MeasureTheory.Measure ℝ) [MeasureTheory.IsProbabilityMeasure μ]
    (full : μ.real (Ioc (β i) (β i+2*π)) = 1) :
    ∃ j : Fin 6, endpoint α β i j.val ≤ endpoint α β i (j.val+1) ∧
      1/6 ≤ μ.real (Icc (endpoint α β i j.val) (endpoint α β i (j.val+1))) := by
    let A (j : Fin 6) := Icc (endpoint α β i j.val) (endpoint α β i (j.val+1))
    have h : 1 ≤ ∑ j, μ.real (A j) := by
      rw [← full]
      exact (measureReal_mono (μ:=μ) (six_cover α β period i)).trans (measureReal_iUnion_fintype_le A)
    by_contra! bad
    have strict : (∑ j, μ.real (A j)) < ∑ _j : Fin 6, (1:ℝ)/6 := by
      apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      intro j _
      by_cases hj : endpoint α β i j.val ≤ endpoint α β i (j.val+1)
      · exact bad j hj
      simp [A,Icc_eq_empty_of_lt (lt_of_not_ge hj)]
    norm_num at strict
    exact strict.not_ge h

end PachSelection.OppositeThirds
