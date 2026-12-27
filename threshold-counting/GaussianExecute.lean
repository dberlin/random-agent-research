module

public import GaussianMass

@[expose] public section

namespace ThresholdCounting.Normal
open MeasureTheory
open scoped Classical

section
variable {A : ℕ}

/-- Includes either decision at the boundary, even when it carries an atom. -/
theorem ray (hA : 0 < A) (r : ℝ) (s : Set ℝ) (hi : Set.Ioi r ⊆ s) (lo : s ⊆ Set.Ici r) :
    |standard.real s - (grid hA).law.real s| ≤ 4 / (A : ℝ) := by
  let band := Set.Icc (r-stepSize A) (r+stepSize A)
  have hs := stepSize_pos hA
  have hb : standard.real band ≤ 2 * stepSize A := (interval _ _ (by linarith : r-stepSize A ≤ r+stepSize A)).trans_eq (by ring)
  have forward : s ⊆ region A s ∪ (band ∪ {x | (A : ℝ) ≤ |x|}) := by
    intro x hx
    by_cases h : |x| < A
    · obtain ⟨j,hj⟩ := in_cell hA h
      by_cases hy : (midpoint A j : ℝ) ∈ s
      · exact .inl (Set.mem_iUnion.mpr ⟨j,by simpa [hy] using hj⟩)
      have he : (midpoint A j : ℝ) ≤ r := le_of_not_gt fun e => hy (hi e)
      have hxr : r ≤ x := lo hx
      exact .inr (.inl ⟨by linarith,by linarith [(abs_le.mp (near hA j hj)).2]⟩)
    · exact .inr (.inr (le_of_not_gt h))
  have back : region A s ⊆ s ∪ band := by
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    split at hj
    next hy =>
      by_cases h : x ∈ s
      · exact .inl h
      have he : x ≤ r := le_of_not_gt fun e => h (hi e)
      have hmr : r ≤ (midpoint A j : ℝ) := lo hy
      exact .inr ⟨by linarith [(abs_le.mp (near hA j hj)).1],by linarith⟩
    next => contradiction
  have tail := outside (show (0:ℝ) < A by positivity)
  have h1 := ((measureReal_mono (μ := standard) forward).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl ((measureReal_union_le _ _).trans (add_le_add hb tail)))
  have h2 := ((measureReal_mono (μ := standard) back).trans (measureReal_union_le _ _)).trans
    (add_le_add le_rfl hb)
  refine (abs_sub_le _ (standard.real (region A s)) _).trans ?_
  rw [abs_sub_comm (standard.real (region A s))]
  have h3 : |standard.real s - standard.real (region A s)| ≤ 2*stepSize A+1/(A : ℝ)^2 :=
    abs_le.mpr ⟨by linarith [show 0 ≤ 1/(A : ℝ)^2 by positivity],by linarith⟩
  refine (add_le_add h3 (normalized_error hA s)).trans ?_
  have a : (1 : ℝ) ≤ A := by exact_mod_cast hA
  unfold stepSize; field_simp; linarith

end

/-- Rational input; the algorithm uses no transcendental constants. -/
def radius (η : ℚ) := ⌈4 / η⌉₊

lemma radius_pos {η : ℚ} (he : 0 < η) : 0 < radius η := Nat.ceil_pos.mpr (by positivity)

lemma radius_le {η : ℚ} (he : 0 < η) : 4 / (radius η : ℝ) ≤ (η : ℝ) := by
  have : 4 / η ≤ (radius η : ℚ) := Nat.le_ceil _
  have hr := radius_pos he
  have bound : 4 / (radius η : ℚ) ≤ η := by
    apply (div_le_iff₀ (by positivity : (0:ℚ) < radius η)).mpr
    rw [mul_comm]
    exact (div_le_iff₀ he).mp this
  have real_bound := (Rat.cast_le (K := ℝ)).mpr bound
  push_cast at real_bound
  exact real_bound

open ProductPanel
variable {I K : Type} {J : K → Type} {d : ℕ} {ε : ℚ}
  [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ k, Fintype (J k)]

lemma tolerance_pos (v k d : ℕ) (he : 0 < ε) : 0 < Grid.tolerance v k d ε := by
  unfold Grid.tolerance; positivity

def estimate (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) : ℚ :=
  (grid (radius_pos (tolerance_pos (Fintype.card I) (Fintype.card K) d he))).estimate
    io ko js he f hd a event

theorem estimate_spec (io : Order I) (ko : Order K) (js : ∀ k, Order (J k)) (he : 0 < ε)
    (hr : ε ≤ 1) (f : ∀ k, J k → Monomial I) (hd : ∀ k j, (f k j).degree ≤ d) (a : K → ℚ)
    (event : (K → Bool) → Bool) :
    |(∫ x : I → ℝ, Independent.query f a event x ∂Measure.pi (fun _ => standard)) -
      (estimate io ko js he f hd a event : ℝ)| ≤ 13 * (ε : ℝ) / 32 := by
  have ht := tolerance_pos (Fintype.card I) (Fintype.card K) d he
  exact Grid.estimate_spec (grid (radius_pos ht)) io ko js he hr f hd a event
    (fun r => (ray _ r _ Set.Ioi_subset_Ici_self Set.Subset.rfl).trans (radius_le ht))
    (fun r => (ray _ r _ Set.Subset.rfl Set.Ioi_subset_Ici_self).trans (radius_le ht))

end ThresholdCounting.Normal
