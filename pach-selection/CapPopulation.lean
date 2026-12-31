module

public import CapGeneric
public import CapSelections

@[expose] public section
noncomputable section
namespace PachSelection.LiftBound.Cap
open MeasureTheory Finset Metric
variable {k : ℕ} {M : ℝ} {α : Type} [Fintype α]
local notation "ι" => Fin (k+1)
local notation "E" => PachPoint k

/-- One population across colors, with no constraint that their sample
    sizes agree or have bounded ratios. -/
def population {n : ι → ℕ} (X : ∀ i, Fin (n i) → E) (a : Σ i, Fin (n i)) := X a.1 a.2

def Joint {n : ι → ℕ} (X : ∀ i, Fin (n i) → E) :=
  Function.Injective (population X) ∧
    ∀ e : ι ↪ (Σ i, Fin (n i)), AffineIndependent ℝ (population X ∘ e)

lemma Joint.inj {n : ι → ℕ} {X : ∀ i, Fin (n i) → E} (h : Joint X) (i : ι) :
    Function.Injective (X i) := by
  intro a b e
  have he : (⟨i,a⟩ : Σ i, Fin (n i)) = ⟨i,b⟩ := h.1 e
  exact eq_of_heq (Sigma.mk.inj he).2

lemma Joint.card {n : ι → ℕ} {X : ∀ i, Fin (n i) → E} (h : Joint X) (i : ι) :
    (points (X i)).card = n i := by
  rw [points,card_image_of_injective _ (h.inj i),card_univ,Fintype.card_fin]

lemma allocation_realize (hk : 0 < k) (C : ι → CompactColor k) (hC : ∀ i, DensityBound (C i) M)
    (K : ι → Set E) (hc : ∀ i, IsCompact (K i)) (hK : ∀ i, (C i).μ (K i)ᶜ = 0)
    (P : Partition k α) (n : ι → ℕ) (A : ∀ i, Allocation (P.weight (C i).μ) (n i)) :
    ∃ X : ∀ i, Fin (n i) → E, Joint X ∧ ∀ i j, X i j ∈ K i ∧ P.tag (X i j) = (A i).cell j := by
  let B := fun a : Σ i, Fin (n i) => K a.1 ∩ P.piece ((A a.1).cell a.2)
  have pos (a : Σ i, Fin (n i)) : (C a.1).μ (B a) ≠ 0 := by
    intro h
    have hz := measure_mono_null (show P.piece ((A a.1).cell a.2) ⊆ (K a.1)ᶜ ∪ B a from
      fun x hx => (em (x ∈ K a.1)).elim (fun e => Or.inr ⟨e,hx⟩) Or.inl)
      (measure_union_null (hK a.1) h)
    exact ((A a.1).pos a.2).ne' (by change ((C a.1).μ _).toReal = 0; rw [hz,ENNReal.toReal_zero])
  obtain ⟨x,hx,mem⟩ := generic_cells (fun a : Σ i, Fin (n i) => C a.1) (fun a => hC a.1) B
    (fun a => (hc a.1).measurableSet.inter (P.measurable _)) pos
  exact ⟨fun i j => x ⟨i,j⟩,⟨hx.inj hk,hx.affine_independent⟩,fun i j => mem ⟨i,j⟩⟩

end PachSelection.LiftBound.Cap
