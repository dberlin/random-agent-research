module

public import PachRecovery
public import PachScaling

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Matrix

/-- The coefficient normalization used by both lower bounds. -/
def determinantFloor (d : ℕ) : ℝ := (d.factorial:ℝ) / (d:ℝ)^d

/-- Gurvits' mixed discriminant bound in its squarefree coefficient convention.
The pencil is `det (∑ zᵢ Aᵢ)`; there is no additional division by `d!`. -/
def Gurvits (d : ℕ) : Prop := 0 < d →
  ∀ A : Fin d → Matrix (Fin d) (Fin d) ℝ, (∀ i, (A i).PosSemidef) →
    (∀ i, (A i).trace = 1) → (∑ i, A i) = 1 →
    determinantFloor d ≤ (momentPencil A).coeff (groupedExponent d)

variable {d : ℕ} {κ : Fin d → Type*} [∀ i, Fintype (κ i)]
  {q : ∀ i, κ i → ℝ} {X : ∀ i, κ i → Fin d → ℝ}

theorem determinantFloor_pos (hd : 0 < d) : 0 < determinantFloor d := by
  unfold determinantFloor
  positivity

theorem determinantFloor_div (hd : 0 < d) :
    determinantFloor d / (d:ℝ) = (d.factorial:ℝ) / (d:ℝ)^(d+1) := by
  rw [determinantFloor,pow_succ]
  field_simp

theorem frameWeight_coefficient (q : ∀ i, κ i → ℝ) (X : ∀ i, κ i → Fin d → ℝ) :
    (momentPencil (fun i => frameMoment (q i) (X i))).coeff (groupedExponent d) =
      ∑ J, frameWeight q X J := momentPencil_coefficient q X

/-- Apply the same input to the original law of Proposition 2 or the optimized
law of Theorem 2′. No nonzero determinant assumption on individual tuples. -/
theorem frameWeight_floor (hd : 0 < d) (hg : Gurvits d)
    (hq : ∀ i j, 0 ≤ q i j) (hs : ∀ i, ∑ j, q i j = 1)
    (hu : ∀ i j, X i j ⬝ᵥ X i j = 1) (hiso : ∑ i, frameMoment (q i) (X i) = 1) :
    determinantFloor d ≤ ∑ J, frameWeight q X J := by
  rw [← frameWeight_coefficient]
  exact hg hd _ (fun i => frameMoment_psd (hq i) _) (fun i => frameMoment_trace (hs i) (hu i)) hiso

#check frameWeight_coefficient
#check frameWeight_floor
#print axioms frameWeight_coefficient
#print axioms frameWeight_floor

end PachSelection
