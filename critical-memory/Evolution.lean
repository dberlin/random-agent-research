module
public import Waves

@[expose] public section
namespace CriticalMemory
noncomputable section

open Buffer

private lemma mean_error (p : Source) (f g e : Letter → ℝ)
    (he : ∀ x, |f x - g x| ≤ e x) : |mean p f - mean p g| ≤ mean p e := by
  have h₁ : mean p g ≤ mean p f + mean p e := by
    rw [← mean_add]
    exact mean_mono p fun x => by linarith only [(abs_le.mp (he x)).1]
  have h₂ : mean p f ≤ mean p g + mean p e := by
    rw [← mean_add]
    exact mean_mono p fun x => by linarith only [(abs_le.mp (he x)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The discounted one-step errors accumulate at most linearly, with boundary
errors charged to the actual squared overshoots along the path. -/
theorem mode_error (p : Source) (k : ℕ) (he : StepEstimate p k) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ h : ℝ, 1 ≤ h → decay p k ≤ h^2 → ∀ n : ℕ,
      |mode p k h n - (1 - decay p k / h^2)^n| ≤
        n * (A / h^3) + A / h^2 * expect p n (Buffer.squares p h 0) := by
  obtain ⟨A, hA, step⟩ := he
  refine ⟨A, hA, ?_⟩
  intro h hh hd n
  have hh' : 0 < h := lt_of_lt_of_le zero_lt_one hh
  have hv : 0 ≤ variance p := by
    unfold variance mean
    exact Finset.sum_nonneg fun x _ => mul_nonneg (mass_pos p x).le (sq_nonneg (z p x))
  have hd' : 0 ≤ decay p k := by unfold decay; positivity
  let r := 1 - decay p k / h^2
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one (by positivity : 0 < h^2)).mpr hd)
  have hr' : r ≤ 1 := sub_le_self _ (div_nonneg hd' (sq_nonneg _))
  have aux (c : ℝ) (hc : c ∈ Set.Icc 0 h) :
      |expect p n (fun xs => wave k h (level p h c xs)) - r^n * wave k h c| ≤
        n * (A / h^3) + A / h^2 * expect p n (squares p h c) := by
    induction n generalizing c with
    | zero => simp [expect, level, squares]
    | succ n ih =>
      let next := fun x => clip h (c - z p x)
      have hm := mean_error p
        (fun x => expect p n (fun xs => wave k h (level p h (next x) xs)))
        (fun x => r^n * wave k h (next x))
        (fun x => n * (A / h^3) + A / h^2 * expect p n (squares p h (next x)))
        (fun x => ih (next x) ⟨le_min hh'.le (le_max_left _ _), min_le_left _ _⟩)
      rw [mean_mul, mean_add, mean_const, mean_mul] at hm
      let v := mean p (fun x => wave k h (next x))
      have hs : |r^n * v - r^(n+1) * wave k h c| ≤ A / h^3 + A / h^2 * mean p
          (fun x => max 0 (z p x - c)^2 + max 0 (c - z p x - h)^2) := by
        rw [pow_succ, mul_assoc, ← mul_sub, abs_mul, abs_of_nonneg (pow_nonneg hr n)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hr hr')).trans (step h hh c hc)
      refine (abs_sub_le _ (r^n * v) _).trans ((add_le_add hm hs).trans ?_)
      simp only [squares, expect, expect_add, expect_const, mean_add, Nat.cast_succ, next]
      exact le_of_eq (by ring)
  simpa [mode, r, wave] using aux 0 ⟨le_rfl, hh'.le⟩

end
end CriticalMemory
