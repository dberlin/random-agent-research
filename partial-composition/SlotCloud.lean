module
public import SlotGrowth

@[expose] public section
namespace PartialComposition.Secret.Linear.Slot
open Finset Polynomial
open scoped Classical
noncomputable section

/-- Only one extra evaluation point, zero, is needed outside the box. -/
def Across (a t : ℝ) : Prop := t = 0 ∨ a ≤ t ∧ t ≤ 1

structure Cloud (G A : Type) [Fintype G] [Fintype A] (a : ℝ) where
  μ : ℝ → Row G A → ℝ
  mass : ∀ t, Across a t → ∑ x, μ t x = 1
  pos : ∀ t, Across a t → ∀ x, 0 ≤ μ t x
  broken : ∀ t, a ≤ t → t ≤ 1 → ∀ x, μ t x ≠ 0 → dead x
  origin : ∀ x, μ 0 x ≠ 0 → ∃ z, x = single z
  line : ∀ {d : ℕ} {f : Row G A → ℝ}, d < Fintype.card G → Deg (ordinary _).coord d f →
    ∃ h : ℝ[X], h.natDegree ≤ d-1 ∧ ∀ t, Across a t → h.eval t = ∑ x, μ t x * f x

end
end PartialComposition.Secret.Linear.Slot
