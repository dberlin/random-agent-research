import Density

noncomputable section
namespace ResidueMatching
open Finset Filter Real
variable {X Q : ℕ} {ν : ℕ → ℝ}

/-- Point masses (extended by zero), not the density relative to uniform. -/
def law (X : ℕ) (ν : ℕ → ℝ) (x : ℕ) : ℝ :=
  if x ∈ segment X then ν x / (segment X).card else 0

structure Probability (X Q : ℕ) (μ : ℕ → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  outside : ∀ x, x ∉ segment X → μ x = 0
  total : ∑ x ∈ segment X, μ x = 1
  residue : ∀ d : ℕ, 1 ≤ d → d ≤ Q → ∀ a : ℕ,
    ∑ x ∈ (segment X).filter (fun x => x % d = a % d), μ x =
      ((segment X).filter (fun x => x % d = a % d)).card / ((segment X).card:ℝ)

lemma law_sum {t : Finset ℕ} (ht : t ⊆ segment X) :
    ∑ x ∈ t, law X ν x = (∑ x ∈ t, ν x) / (segment X).card := by
  rw [sum_div]; exact sum_congr rfl fun x hx => by simp [law,ht hx]

lemma Matches.probability (h : Matches X Q ν) : Probability X Q (law X ν) := by
  refine ⟨fun x => ?_, fun x hx => by simp [law,hx], ?_, ?_⟩
  · unfold law; split
    · exact div_nonneg (h.nonnegative x) (by positivity)
    exact le_rfl
  · rw [law_sum (Subset.refl _), h.total, div_self (Nat.cast_ne_zero.mpr h.nonempty.ne')]
  intro d hd hq a
  rw [law_sum (filter_subset _ _),h.residue d hd hq a]

/-- Theorem 1. The window can be fixed before the primes and weights are chosen.
The explicit constants in `Prescribed` are uniform in that choice. -/
theorem prescribed_density : ∀ᶠ n : ℕ in atTop, ∃ w : ℕ → ℝ,
    ∀ (R : Finset ℕ) (b : ℕ → ℝ), R.Nonempty →
      (∀ r ∈ R, r.Prime ∧ √((2:ℝ)^n)/2 ≤ r ∧ (r:ℝ) ≤ 2*√((2:ℝ)^n)) →
      (∀ r ∈ R, 0 ≤ b r) → (∑ r ∈ R, b r) = 1 →
    ∃ ν, Prescribed n (2^n) (cutoff n) R b ν w ∧
      Probability (2^n) ⌊√((2:ℝ)^n)/(2^16*(n:ℝ)^3)⌋₊ (law (2^n) ν) := by
  filter_upwards [scales] with n s
  obtain ⟨w,hw⟩ := smooth s
  refine ⟨w, ?_⟩
  intro R b _ hr hb ht
  have mix : Mixture (2^n) R b := ⟨by simpa [largePrime] using hr,hb,ht⟩
  obtain ⟨ν,h⟩ := construct s hw mix
  exact ⟨ν,h,h.toMatches.probability⟩

/-- The single-prime variant. Every exceptional atom is on a reserve square. -/
theorem prescribed_prime : ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, largePrime (2^n) r →
    ∃ μ : ℕ → ℝ, Probability (2^n) (cutoff n) μ ∧
      (∀ x, 0 < μ x → r ∣ x ∨ ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2*n ∧ p^2 ∣ x) ∧
      1 - 8/(n:ℝ)^3 ≤ ∑ x ∈ (segment (2^n)).filter (fun x => r ∣ x), μ x := by
  filter_upwards [scales] with n s
  intro r hr
  obtain ⟨w,hw⟩ := smooth s
  have mix : Mixture (2^n) {r} (fun _ => 1) := ⟨by simpa using hr,by simp,by simp⟩
  obtain ⟨ν,h⟩ := construct s hw mix
  have prob := h.toMatches.probability
  have hz (x) : H {r} (fun _ => 1) x = 0 ↔ ¬r ∣ x := by
    have hr0 : (r:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hr.1.ne_zero
    by_cases hd : r ∣ x <;> simp [H,hit,hd,hr0]
  refine ⟨_,prob,?_,?_⟩
  · intro x hx
    by_cases hd : r ∣ x
    · exact Or.inl hd
    have hν : 0 < ν x := by
      unfold law at hx; split at hx
      · exact (div_pos_iff_of_pos_right (by exact_mod_cast h.nonempty)).mp hx
      · exact (lt_irrefl _ hx).elim
    obtain ⟨p,hp,he⟩ := (h.support x hν).resolve_right (by rw [(hz x).mpr hd]; simp)
    obtain ⟨hl,hu,hp'⟩ := mem_band.mp hp
    exact Or.inr ⟨p,hp',hl,hu,he⟩
  · have he := h.exceptional
    unfold expectation at he
    simp only [hz,← sum_filter] at he
    rw [← law_sum (filter_subset _ _)] at he
    have ht := prob.total
    rw [← sum_filter_add_sum_filter_not _ (fun x => r ∣ x)] at ht
    linarith

#print axioms prescribed_density
#print axioms prescribed_prime
end ResidueMatching
