module

public import PressureRigidity
public import PressureSupport

@[expose] public section
open MeasureTheory Filter Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

/-- The uniform-measure row, integrated against unnormalized volume on a unit tangent body. -/
noncomputable def uniformRow (K : Set E) (v : E) : ℝ :=
  ∫ x in K, ⟪v, x⟫ ^ 2 + ⟪v, x⟫

theorem sum_uniform_rows {K : Set E} {u : I → E} {θ : I → ℝ}
    (hint : ∀ i, IntegrableOn (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫) K volume)
    (hv : ∀ x : E, (∑ i, θ i * ⟪u i, x⟫) = 0)
    (htight : ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2) :
    (∑ i, θ i * uniformRow K (u i)) = ∫ x in K, ‖x‖ ^ 2 := by
  let f (i : I) (x : E) := θ i * (⟪u i, x⟫ ^ 2 + ⟪u i, x⟫)
  have hi (i : I) : Integrable (f i) (volume.restrict K) := Integrable.const_mul (hint i) (θ i)
  have he (x : E) : (∑ i, f i x) = ‖x‖ ^ 2 := by
    simp only [f, mul_add, Finset.sum_add_distrib, hv, add_zero]
    refine Eq.trans ?_ (htight x)
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
  calc
    _ = ∑ i, ∫ x in K, f i x := by
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_const_mul (θ i) (fun x => ⟪u i, x⟫ ^ 2 + ⟪u i, x⟫)).symm
    _ = ∫ x in K, ∑ i, f i x := (integral_finsetSum _ (fun i _ => hi i)).symm
    _ = _ := integral_congr_ae (Eventually.of_forall he)

theorem uniform_row_rigidity {u : I → E} {θ : I → ℝ} (hu : ∀ i, ‖u i‖ = 1)
    (hθ : ∀ i, 0 < θ i) (hS : (∑ i, θ i) = d)
    (htight : ∀ x : E, (∑ i, θ i * ⟪x, u i⟫ ^ 2) = ‖x‖ ^ 2)
    {D : ℝ} {R : I → ℝ} (hupper : (∑ i, θ i * R i) ≤ d * D / 3)
    (hlower : ∀ i, 2 * D / 3 - D / (6 * θ i) ≤ R i)
    (heq : ∀ i, R i = 2 * D / 3 - D / (6 * θ i) →
      ∀ᵐ x ∂(volume : Measure E), (∀ j, ⟪u j, x⟫ ≤ 1) → -1 ≤ ⟪u i, x⟫) : IsSignedONB u := by
  let g (i : I) := θ i * (R i - (2 * D / 3 - D / (6 * θ i)))
  have hg (i : I) : 0 ≤ g i := mul_nonneg (hθ i).le (sub_nonneg.mpr (hlower i))
  have he (i : I) : g i = θ i * R i - θ i * (2 * D / 3) + D / 6 := by
    unfold g
    have hp := hθ i
    field_simp
    ring
  have hs : (∑ i, g i) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun i _ => hg i)
    simp only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hS,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [hupper]
  refine signedONB_of_tight_antipodal (c := 1) hu hθ (by rw [hS, mul_one])
    (fun x => by rw [htight, one_mul]) fun i => ?_
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hg i)).mp hs i (Finset.mem_univ i)
  have hr := sub_eq_zero.mp ((mul_eq_zero.mp hi).resolve_left (hθ i).ne')
  exact antipode_of_support volume hu one_pos i (heq i hr)

end GaussianOrthoplex
