module

public import FaceTriangleCap

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open Finset
variable {n : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)
local notation "E" => Fin (n+1) → ℝ

/-- A centroid in the open positive cone of any nonempty collection of
normals sees a strictly negative dot product at an outside normal. -/
lemma outside_centroid {I : Finset ι} (hI : I.Nonempty) {z : E}
    (hz : ∀ i ∈ I, 0 < T.u i ⬝ᵥ z) : ∃ j ∉ I, T.u j ⬝ᵥ z < 0 := by
  have he := congrArg (fun v => v ⬝ᵥ z) T.equilibrium
  simp only [sum_dotProduct,smul_dotProduct,smul_eq_mul,zero_dotProduct] at he
  obtain ⟨i,hi⟩ := hI
  by_contra! h
  have h₁ (j : ι) (_ : j ∈ univ) : 0 ≤ T.weight j*(T.u j ⬝ᵥ z) := by
    apply mul_nonneg (T.weight_pos j).le
    exact if hj : j ∈ I then (hz j hj).le else h j hj
  have h₂ := single_le_sum h₁ (mem_univ i)
  rw [he] at h₂
  exact (mul_pos (T.weight_pos i) (hz i hi)).not_ge h₂

/-- Separates the law-level noisy cut input from choosing one outside
normal; no additional positioning or area hypotheses on the simplex. -/
theorem noisy_extension (h : ∀ I : Finset ι, I.card = 3 → ∃ z : E,
    (∀ i ∈ I, 0 < T.u i ⬝ᵥ z) ∧
    ∀ j ∉ I, T.u j ⬝ᵥ z < 0 → T.weights.angle (insert j I) ≤ 5/9*T.weights.angle I) :
    ∀ I : Finset ι, I.card = 3 → ∃ j ∉ I, T.weights.angle (insert j I) ≤ 5/9*T.weights.angle I := by
  intro I hI
  obtain ⟨z,hz,hcut⟩ := h I hI
  obtain ⟨j,hj,hj'⟩ := T.outside_centroid (card_pos.mp (by omega)) hz
  exact ⟨j,hj,hcut j hj hj'⟩

end PachSelection.FacetSimplex
