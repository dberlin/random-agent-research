module

public import PachStrictRay
public import PachBorel

@[expose] public section
noncomputable section
namespace PachSelection
open Finset Filter Real
variable {k : ℕ} {c : ℝ}

/-- The original sets are nonempty, with no equal-size or disjointness
condition. General position is imposed only for the stronger conclusion. -/
def FiniteSelection (k : ℕ) (c : ℝ) : Prop :=
  ∀ X : Fin (k+1) → Finset (PachPoint k), (∀ i, (X i).Nonempty) →
    ∃ (Y : Fin (k+1) → Finset (PachPoint k)) (p : PachPoint k),
      (∀ i, Y i ⊆ X i ∧ c * (X i).card ≤ ((Y i).card : ℝ)) ∧
      ∀ x : Fin (k+1) → PachPoint k, (∀ i, x i ∈ Y i) →
        p ∈ convexHull ℝ (Set.range x) ∧
          ((∀ y : Fin (k+1) → PachPoint k, (∀ i, y i ∈ X i) → AffineIndependent ℝ y) →
            p ∈ interior (convexHull ℝ (Set.range x)))

/-- Use the original class cardinality in each denominator separately. -/
theorem WeightedSelection.finite (h : WeightedSelection k c) : FiniteSelection k c := by
  classical
  intro X hX
  let : ∀ i, Nonempty ↥(X i) := fun i => (hX i).to_subtype
  let P := fun i (_ : ↥(X i)) => ((X i).card:ℝ)⁻¹
  have hp (i) : 0 < ((X i).card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr (hX i))
  have hs (i) : ∑ j, P i j = 1 := by simp [P,(hp i).ne']
  obtain ⟨T,p,hT,hp'⟩ := h (fun i => ↥(X i)) P (fun i _ => inv_pos.mpr (hp i)) hs
    (fun _ j => j.val)
  refine ⟨fun i => (T i).image Subtype.val,p,fun i => ⟨?_,?_⟩,?_⟩
  · intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact j.property
  · rw [card_image_of_injective _ Subtype.val_injective]
    apply (le_div_iff₀ (hp i)).mp
    simpa only [P,sum_const,nsmul_eq_mul,div_eq_mul_inv] using hT i
  · intro x hx
    choose J hJ he using fun i => mem_image.mp (hx i)
    have h' := hp' J hJ
    rw [← show (fun i => (J i).val) = x from funext he]
    exact ⟨h'.1,fun ha => h'.2 (fun K => ha _ (fun i => (K i).property))⟩

/-- The full version of the cone-to-simplex transfer, at one and the
same fraction for weighted lists, arbitrary nonempty sets and Borel laws. -/
theorem WeightedRays.all_classes (h : WeightedRays k c) (hc : 0 < c) :
    WeightedSelection k c ∧ FiniteSelection k c ∧ MeasureGuarantees k c ∧ c ≤ selectionConstant k := by
  have hw := h.weighted hc
  have hs := h.selection hc
  exact ⟨hs,hs.finite,hw.measures hc,hw.guarantees.le_selectionConstant⟩

/-- The sharp lower bound in Theorem 1, including its strict-interior
clause, with a single uniform loss constant across all three settings. -/
theorem sharp_all_classes : ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ k : ℕ in atTop,
    let c := exp (-(A * ((k : ℝ) + 1) ^ (1 - (1 : ℝ) / 16000000000))) /
      ((k.factorial : ℝ) * ballKappa (k+1))
    WeightedSelection k c ∧ FiniteSelection k c ∧ MeasureGuarantees k c ∧ c ≤ selectionConstant k := by
  obtain ⟨A,hA,h⟩ := eventually_weighted_rays
  refine ⟨A,hA,h.mono fun k hk => hk.all_classes ?_⟩
  exact div_pos (exp_pos _) (mul_pos (by exact_mod_cast Nat.factorial_pos k)
    (ballKappa_pos (Nat.succ_pos k)))

end PachSelection
