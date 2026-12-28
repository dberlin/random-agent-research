module

public import MaryDegree
public import MaryPolynomial

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

section Hamming

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : ι → Type} {B : Type}
  (f : (∀ i, A i) → B)

/-- Definition 2 in terms of the set of differing coordinates. -/
lemma edge_iff (x y : ∀ i, A i) (i : ι) :
    Edge f i x y ↔ f y ≠ f x ∧ (univ.filter fun j => y j ≠ x j) = {i} := by
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h, ?_⟩
    ext j
    rw [mem_filter, and_iff_right (mem_univ _), mem_singleton]
    constructor
    · exact fun hj => Classical.byContradiction fun hji => hj (he j hji)
    · intro hji hj
      subst j
      apply h
      apply congrArg f
      funext k
      by_cases hk : k = i
      · exact hk ▸ hj
      · exact he k hk
  · rintro ⟨h, hs⟩
    refine ⟨h, fun j hj => ?_⟩
    by_contra hne
    have hmem : j ∈ (univ.filter fun z => y z ≠ x z) := mem_filter.mpr ⟨mem_univ _, hne⟩
    exact hj (mem_singleton.mp (hs ▸ hmem))

lemma neighbors_hamming [∀ i, Fintype (A i)] (x : ∀ i, A i) :
    neighbors f x = univ.filter fun y => f y ≠ f x ∧ (univ.filter fun i => y i ≠ x i).card = 1 := by
  ext y
  rw [mem_neighbors, mem_filter, and_iff_right (mem_univ _), card_eq_one]
  simp only [edge_iff, exists_and_left]

end Hamming

variable {n : ℕ} (A : Fin n → Finset ℝ) (B : Finset ℝ)

abbrev letters (A : Fin n → Finset ℝ) (i : Fin n) := ↥(A i)

def nodes (i : Fin n) : letters A i → ℝ := Subtype.val

/-- Theorem 1 on real finite sets, with the two kinds of monomial witness
combined. The weight vector is quantified after the coefficient witness. -/
theorem product_bound (hA : ∀ i, 2 ≤ (A i).card) (f : (∀ i, letters A i) → ↥B)
    (μ : Exponent (letters A))
    (hc : coeff (nodes A) (Subtype.val ∘ f) μ ≠ 0 ∨ ∃ b, coeff (nodes A) (level f b) μ ≠ 0) :
    (∀ c : Fin n → ℝ, ∑ i ∈ active μ, c i ^ 2 * ((A i).card - 1 : ℕ) ≤ spectral f c ^ 2) ∧
    Real.sqrt ((∑ i ∈ active μ, ((A i).card - 1) : ℕ) : ℝ) ≤ spectral f (fun _ => 1) ∧
    Real.sqrt (degree (nodes A) (Subtype.val ∘ f)) ≤ spectral f (fun _ => 1) ∧
    spectral f (fun _ => 1) ≤ sensitivity f ∧
    ∀ b₀ b₁, (∀ x, f x = b₀ ∨ f x = b₁) →
      spectral f (fun _ => 1) ^ 2 ≤ (directional f b₀ : ℝ) * directional f b₁ := by
  have ht (i : Fin n) : Function.Injective (nodes A i) := Subtype.val_injective
  have hm (i : Fin n) : 2 ≤ Fintype.card (letters A i) := by simpa [letters] using hA i
  have hw (c : Fin n → ℝ) :
      ∑ i ∈ active μ, c i ^ 2 * ((A i).card - 1 : ℕ) ≤ spectral f c ^ 2 := by
    obtain ⟨b, hb⟩ := hc.elim (exists_level (nodes A) f Subtype.val) id
    simpa only [letters, Fintype.card_coe] using weighted_indicator f c (nodes A) ht hm b hb
  obtain ⟨hd, hs⟩ := sensitivity_degree f (nodes A) ht hm Subtype.val
  exact ⟨hw, Real.sqrt_le_iff.mpr ⟨norm_nonneg _, by simpa using hw (fun _ => 1)⟩,
    hd, hs, fun _ _ => spectral_sq_le_directional f⟩

end MarySensitivity
