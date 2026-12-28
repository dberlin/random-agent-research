module

public import MaryWeighted

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {ι : Type} [Fintype ι] [LinearOrder ι] {A : ι → Type} [∀ i, Fintype (A i)]
  {B : Type} (f : (∀ i, A i) → B) (t : ∀ i, A i → ℝ)

/-- Maximum support size among all output indicators, zero included. -/
def maxLevelDegree [Fintype B] : ℕ := univ.sup fun b => varDegree t (level f b)

omit [LinearOrder ι] in
lemma exponent_le (μ : Exponent A) :
    (∑ i, (μ i).val) ≤ ∑ i ∈ active μ, (Fintype.card (A i) - 1) := by
  rw [active, sum_filter]
  apply sum_le_sum
  intro i _
  split_ifs with hi
  · exact Nat.le_sub_one_of_lt (μ i).isLt
  · exact le_of_eq (not_not.mp hi)

lemma varDegree_le_levels [Fintype B] (r : B → ℝ) :
    varDegree t (r ∘ f) ≤ maxLevelDegree f t := by
  apply Finset.sup_le
  intro μ hμ
  obtain ⟨b, hb⟩ := exists_level t f r (mem_filter.mp hμ).2
  exact (le_sup (f := fun ν => (active ν).card) (mem_filter.mpr ⟨mem_univ μ, hb⟩) :
    (active μ).card ≤ varDegree t (level f b)).trans
    (le_sup (f := fun a => varDegree t (level f a)) (mem_univ b))

lemma real_sup_le {X : Type} (s : Finset X) (u : X → ℕ) {a K : ℝ} (hK : 0 ≤ K)
    (h : ∀ x ∈ s, a * u x ≤ K) : a * ↑(s.sup u : ℕ) ≤ K := by
  by_cases hs : s.Nonempty
  · obtain ⟨x, hx, he⟩ := exists_mem_eq_sup s hs u
    rw [he]
    exact h x hx
  · simp [not_nonempty_iff_eq_empty.mp hs, hK]

variable (ht : ∀ i, Function.Injective (t i)) (hm : ∀ i, 2 ≤ Fintype.card (A i))

include ht hm in
lemma unit_support [Fintype B] (r : B → ℝ) {μ : Exponent A} (h : coeff t (r ∘ f) μ ≠ 0) :
    ((∑ i ∈ active μ, (Fintype.card (A i) - 1) : ℕ) : ℝ) ≤ spectral f (fun _ => 1) ^ 2 := by
  simpa using weighted f (fun _ => 1) t ht hm r h

include ht hm in
lemma degree_le_spectral_sq [Fintype B] (r : B → ℝ) :
    (degree t (r ∘ f) : ℝ) ≤ spectral f (fun _ => 1) ^ 2 := by
  rw [← one_mul (degree t (r ∘ f) : ℝ)]
  apply real_sup_le _ _ (sq_nonneg _)
  intro μ hμ
  rw [one_mul]
  exact (Nat.cast_le.mpr (exponent_le μ)).trans
    (unit_support f t ht hm r (mem_filter.mp hμ).2)

include ht hm in
/-- Theorem 1(2), with the maximum-total-degree choice handled by the finite sup. -/
theorem sensitivity_degree [Fintype B] (r : B → ℝ) :
    Real.sqrt (degree t (r ∘ f)) ≤ spectral f (fun _ => 1) ∧
      spectral f (fun _ => 1) ≤ sensitivity f :=
  ⟨Real.sqrt_le_iff.mpr ⟨norm_nonneg _, degree_le_spectral_sq f t ht hm r⟩,
    spectral_le_sensitivity f⟩

include ht hm in
/-- Theorem 1(3), valid for any two output labels. -/
theorem boolean_degree [Fintype B] (r : B → ℝ) {b₀ b₁ : B}
    (hb : ∀ x, f x = b₀ ∨ f x = b₁) :
    (degree t (r ∘ f) : ℝ) ≤ spectral f (fun _ => 1) ^ 2 ∧
      spectral f (fun _ => 1) ^ 2 ≤ (directional f b₀ : ℝ) * directional f b₁ :=
  ⟨degree_le_spectral_sq f t ht hm r, spectral_sq_le_directional f hb⟩

variable {m : ℕ} (hsize : ∀ i, Fintype.card (A i) = m) (h₂ : 2 ≤ m)

include hsize in
lemma degree_le_varDegree (h : (∀ i, A i) → ℝ) :
    degree t h ≤ (m - 1) * varDegree t h := by
  apply Finset.sup_le
  intro μ hμ
  refine (exponent_le μ).trans ?_
  simp only [hsize, sum_const, smul_eq_mul, mul_comm _ (m - 1)]
  exact Nat.mul_le_mul_left _ (le_sup (f := fun ν => (active ν).card) hμ)

/-- Ceiling is taken in the reals before converting to a natural number. -/
def rounded (m d : ℕ) : ℕ := ⌈(d : ℝ) / ((m - 1 : ℕ) : ℝ)⌉₊

include hsize h₂ in
lemma rounding_chain (h : (∀ i, A i) → ℝ) :
    degree t h ≤ (m - 1) * rounded m (degree t h) ∧ rounded m (degree t h) ≤ varDegree t h := by
  have hpos : 0 < ((m - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h₂)
  constructor
  · have he := (div_le_iff₀' hpos).mp (Nat.le_ceil ((degree t h : ℝ) / ((m - 1 : ℕ) : ℝ)))
    unfold rounded
    exact_mod_cast he
  · apply Nat.ceil_le.mpr
    apply (div_le_iff₀' hpos).mpr
    exact_mod_cast degree_le_varDegree t hsize h

include ht hsize h₂ in
lemma levels_le_spectral_sq [Fintype B] :
    ((m - 1 : ℕ) : ℝ) * maxLevelDegree f t ≤ spectral f (fun _ => 1) ^ 2 := by
  apply real_sup_le _ _ (sq_nonneg _)
  intro b _
  apply real_sup_le _ _ (sq_nonneg _)
  intro μ hμ
  have hm' (i : ι) : 2 ≤ Fintype.card (A i) := (hsize i).symm ▸ h₂
  simpa [hsize, mul_comm] using weighted_indicator f (fun _ => 1) t ht hm' b (mem_filter.mp hμ).2

include ht hsize h₂ in
/-- Corollary 1. Equal sizes suffice; even the locations of the nodes may vary. -/
theorem uniform [Fintype B] (r : B → ℝ) :
    Real.sqrt (degree t (r ∘ f)) ≤ Real.sqrt (((m - 1) * rounded m (degree t (r ∘ f)) : ℕ) : ℝ) ∧
    Real.sqrt (((m - 1) * rounded m (degree t (r ∘ f)) : ℕ) : ℝ) ≤
      Real.sqrt (((m - 1) * varDegree t (r ∘ f) : ℕ) : ℝ) ∧
    Real.sqrt (((m - 1) * varDegree t (r ∘ f) : ℕ) : ℝ) ≤
      Real.sqrt (((m - 1) * maxLevelDegree f t : ℕ) : ℝ) ∧
    Real.sqrt (((m - 1) * maxLevelDegree f t : ℕ) : ℝ) ≤ spectral f (fun _ => 1) ∧
    spectral f (fun _ => 1) ≤ sensitivity f := by
  obtain ⟨h₁, h₃⟩ := rounding_chain t hsize h₂ (r ∘ f)
  refine ⟨Real.sqrt_le_sqrt (Nat.cast_le.mpr h₁),
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.mul_le_mul_left _ h₃)),
    Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.mul_le_mul_left _ (varDegree_le_levels f t r))),
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, ?_⟩, spectral_le_sensitivity f⟩
  rw [Nat.cast_mul]
  exact levels_le_spectral_sq f t ht hsize h₂

include ht hsize h₂ in
theorem uniform_boolean [Fintype B] (r : B → ℝ) {b₀ b₁ : B}
    (hb : ∀ x, f x = b₀ ∨ f x = b₁) :
    degree t (r ∘ f) ≤ (m - 1) * rounded m (degree t (r ∘ f)) ∧
    (m - 1) * rounded m (degree t (r ∘ f)) ≤ (m - 1) * varDegree t (r ∘ f) ∧
    (((m - 1) * varDegree t (r ∘ f) : ℕ) : ℝ) ≤ spectral f (fun _ => 1) ^ 2 ∧
    spectral f (fun _ => 1) ^ 2 ≤ (directional f b₀ : ℝ) * directional f b₁ := by
  obtain ⟨h₁, h₃⟩ := rounding_chain t hsize h₂ (r ∘ f)
  refine ⟨h₁, Nat.mul_le_mul_left _ h₃, ?_, spectral_sq_le_directional f hb⟩
  rw [Nat.cast_mul]
  exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (varDegree_le_levels f t r))
    (Nat.cast_nonneg _)).trans (levels_le_spectral_sq f t ht hsize h₂)

end MarySensitivity
