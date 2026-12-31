module

public import EntangledPair

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern.Entangled
open scoped Matrix Classical
variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]

/-- The usual isometry condition; fresh local ancillas are allowed. -/
def Gate (U : Matrix C A ℂ) := Uᴴ * U = 1

/-- Intermediate branches of a coherent transfer need not be isometries. -/
def Short (U : Matrix C A ℂ) :=
  ∀ {T : Type} [Fintype T] (v : Matrix A T ℂ), mass (U * v) ≤ mass v

lemma Gate.left {U : Matrix C A ℂ} (g : Gate U) (v : Matrix A B ℂ) : mass (U * v) = mass v := by
  unfold Gate at g
  rw [mass,mass,move_left,← Matrix.mul_assoc,g,Matrix.one_mul]

lemma Gate.right {U : Matrix C B ℂ} (g : Gate U) (v : Matrix A B ℂ) : mass (v * Uᵀ) = mass v := by
  rw [← mass_flip,Matrix.transpose_mul,Matrix.transpose_transpose,g.left,mass_flip]

lemma Gate.short {U : Matrix C A ℂ} (g : Gate U) : Short U := by
  intro T _ v
  exact (g.left v).le

lemma Short.right {U : Matrix C B ℂ} (g : Short U) (v : Matrix A B ℂ) : mass (v * Uᵀ) ≤ mass v := by
  rw [← mass_flip,Matrix.transpose_mul,Matrix.transpose_transpose]
  exact (g vᵀ).trans_eq (mass_flip v)

lemma Short.comp {U : Matrix C A ℂ} {V : Matrix D C ℂ} (g : Short V) (h : Short U) :
    Short (V * U) := by
  intro T _ v
  rw [Matrix.mul_assoc]
  exact (g _).trans (h _)

lemma Short.adjoint {U : Matrix C A ℂ} (h : Short U) : Short Uᴴ := by
  intro T _ v
  have q := young (U * (Uᴴ * v)) v
  rw [move_left] at q
  change 2 * mass (Uᴴ * v) ≤ _ at q
  linarith only [q,h (Uᴴ * v)]

lemma identity : Short (1 : Matrix A A ℂ) := by
  intro T _ v
  rw [Matrix.one_mul]

/-- Pull the second Alice operator and the first Bob operator through
    the real part of the global inner product. No Schmidt basis is used. -/
theorem separate (v : Matrix A B ℂ) (U W : Matrix C A ℂ) (V Z : Matrix D B ℂ) :
    pair (U * v * Vᵀ) (W * v * Zᵀ) =
      pair (Wᴴ * (U * v)) ((v * Zᵀ) * Vᴴᵀ) := by
  rw [move_right,Matrix.mul_assoc W,Matrix.mul_assoc W,pair_symm,move_left,pair_symm]

end PartialComposition.Pattern.Entangled
