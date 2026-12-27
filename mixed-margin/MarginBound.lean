module

public import MarginFlat
public import MarginMatrix
public import MarginDual

@[expose] public section

namespace MixedMargin.Bound

open Finset Budget Projection Envelope

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]

/-- One contraction works against all admissible margin matrices and every
subtraction with columns in U. No reweighting or auxiliary projection is given. -/
theorem dual (U : Submodule ℝ (EuclideanSpace ℝ ι)) {D : ℝ} (hD : 0 < D)
    (hx : (Module.finrank ℝ U : ℝ) / D < 1)
    (u : ι → ℝ) (v : κ → ℝ) (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j)
    (hnu : mean univ (fun i => (u i)⁻¹ ^ 2) = 1)
    (hnv : mean univ (fun j => (v j)⁻¹ ^ 2) = 1)
    (S M : ι → κ → ℝ) (hs : ∀ i j, |S i j| = 1) (hM : ∀ i j, 1 ≤ S i j * M i j)
    (hop : ∀ a : ι → ℝ, ∑ j, (∑ i, a i * scaled u v M i j) ^ 2 ≤
      (Fintype.card ι : ℝ) * Fintype.card κ / D ^ 2 * ∑ i, a i ^ 2) :
    ∃ Z : ι → κ → ℝ, (∀ a : ι → ℝ, ∑ j, (∑ i, a i * Z i j) ^ 2 ≤ ∑ i, a i ^ 2) ∧
      ∀ X A : ι → κ → ℝ, (∀ i j, 1 ≤ S i j * X i j) →
        (∀ j, WithLp.toLp 2 (fun i => A i j) ∈ U) →
        D * √((Fintype.card ι : ℝ) * Fintype.card κ) * R2 (Module.finrank ℝ U / D) ≤
          ∑ i, ∑ j, (X i j - A i j) * Z i j := by
  classical
  have hc (i : ι) : 0 < D * u i ^ 2 / Fintype.card ι := by have := hu i; positivity
  obtain ⟨w, E, hw, he, hp, hb⟩ := Flat.flatten U hc
  obtain ⟨Q, hQ, hdiag, hfix⟩ := MixedMargin.Matrix.matrix U w
  have he' : ∀ i ∈ Eᶜ, w i = 1 := by simp [he]
  have hcap (i : ι) := (hdiag i).le.trans (hp i)
  simp_rw [← hdiag] at hb
  obtain ⟨ho, hpair⟩ := Dual.normalized_dual hQ hD hx (fun i => (hw i).1)
    (fun i => (hw i).2) he' hu hnu hcap hb hv hnv S hs hM hop
  exact ⟨_, ho, fun X A hX hA => hpair X A hX fun j => hfix ⟨_, hA j⟩⟩

end MixedMargin.Bound
