module

public import GuardSparse2Scope
public import GuardSparse2Centre

@[expose] public section

/-! Rational tests for the multipliers and every unselected row. For one
small parameter and one large centre the tests agree with *all* projections,
including inputs of probability zero. -/

namespace ThresholdCounting.ProjectionGuard.Sparse2
open Finset GuardPanel ThresholdCounting.Guard7 Filter Topology Polynomial
noncomputable section

variable {ι D : Type} [Fintype D] [DecidableEq ι] [Fintype ι]
variable {L : ι → D → ℚ} (E : ι → D → ℚ) (θ : ι → ℚ)

def off (x : D → Bool) (t : ℝ) : ι → ℝ :=
  perturb num (fun _ => true) (sparseOffsets (realRows E) (realVec θ) x) t

/-- Offset contribution to the unselected slack. This uses all the bits of a
specified extension, not the union of the supports of selected rows. -/
def differenceP (I : IndependentSet (realRows L)) (j : ι) (x : D → Bool) : ℚ[X] :=
  (∑ i : I.val, C (solve L I.val (crossQ I j) i) * rhoP E θ x i) - rhoP E θ x j

theorem difference_eval (I : IndependentSet (realRows L)) (j : ι) (x : D → Bool) (t : ℝ) :
    evalR t (differenceP E θ I j x) =
      (∑ i : I.val, (solve L I.val (crossQ I j) i : ℝ) * off E θ x t i) - off E θ x t j := by
  simp only [differenceP, evalR_sub, evalR_sum, evalR_mul, evalR_C, rhoP_eval, off]

def orientationQ (I : IndependentSet (realRows L)) (i : ↥I.val) : Bool :=
  polySign (centreP (multQ I i))

def answerQ (I : IndependentSet (realRows L)) (j : ι) (x : D → Bool) : Bool :=
  if residualQ I j = 0 then polySign (differenceP E θ I j x)
  else polySign (centreP (residualQ I j))

private theorem signs_small :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ (I : IndependentSet (realRows L)) (j : ι) (x : D → Bool),
      decide (0 < evalR t (differenceP E θ I j x)) = polySign (differenceP E θ I j x) := by
  refine eventually_all.mpr fun I => eventually_all.mpr fun j => eventually_all.mpr fun x => ?_
  by_cases h : differenceP E θ I j x = 0
  · simp [h,polySign]
  exact eventually_polySign h

/-- Simultaneously realise the orientations, the exact answers, the strict
separations off the selected set and all original threshold decisions. -/
theorem realize_signs (L : ι → D → ℚ) :
    ∃ t T : ℝ, 0 < t ∧
      (∀ (x : D → Bool) (i : ι),
        if originalAnswer (fun _ => true) (realRows L + realRows E) (realVec θ) (bitVector x) i
          then off E θ x t i < realRows L i ⬝ᵥ bitVector x
          else realRows L i ⬝ᵥ bitVector x < off E θ x t i) ∧
      ∀ (I : IndependentSet (realRows L)) (x : D → Bool)
        (p : Projection (realRows L) (off E θ x t) (centre exponent T) I.val),
        (∀ i : ↥I.val, p.orientation i = orientationQ I i) ∧
        (∀ j ∉ I.val, p.answer j = answerQ E θ I j x) ∧ p.OffSet := by
  have ht := eventually_perturb_family (fun _ => true) (realRows L) (0 : D → ℝ)
    num_injective (fun x : D → Bool => sparseOffsets (realRows E) (realVec θ) x)
    (fun x => bitVector x) (zero_lt_one)
  have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,⟨hreal,ht0⟩,hs⟩ := ((ht.and hp).and (signs_small (L := L) E θ)).exists
  let A := fun (I : IndependentSet (realRows L)) (i : ↥I.val) (x : D → Bool) =>
    ∑ k : I.val, (solve L I.val (Pi.single i 1) k : ℝ) * off E θ x t k
  have ho : ∀ᶠ T : ℝ in atTop, ∀ (I : IndependentSet (realRows L)) (i : ↥I.val) (x : D → Bool),
      decide (0 < A I i x + realVec (multQ I i) ⬝ᵥ centre exponent T) = orientationQ I i := by
    refine eventually_all.mpr fun I => eventually_all.mpr fun i => ?_
    filter_upwards [centre_sign (mult_ne_zero I i) (A I i)] with T hT x
    exact (hT x).1
  have ha : ∀ᶠ T : ℝ in atTop, ∀ (I : IndependentSet (realRows L)) (j : ι),
      residualQ I j ≠ 0 → ∀ x : D → Bool,
      decide (0 < evalR t (differenceP E θ I j x) + realVec (residualQ I j) ⬝ᵥ centre exponent T) =
        polySign (centreP (residualQ I j)) ∧
      evalR t (differenceP E θ I j x) + realVec (residualQ I j) ⬝ᵥ centre exponent T ≠ 0 := by
    refine eventually_all.mpr fun I => eventually_all.mpr fun j => ?_
    by_cases hw : residualQ I j = 0
    · exact Eventually.of_forall fun _ h => absurd hw h
    filter_upwards [centre_sign hw (fun x => evalR t (differenceP E θ I j x))] with T hT _
    exact hT
  obtain ⟨T,hT,hA⟩ := (ho.and ha).exists
  refine ⟨t,T,ht0,?_,?_⟩
  · intro x i
    rw [← sparse_originalAnswer (fun _ => true) (realRows L) (realRows E) (realVec θ) x]
    exact ((hreal x).1 i).2
  intro I x p
  have eq (j : ι) : realRows L j ⬝ᵥ p.point - off E θ x t j =
      evalR t (differenceP E θ I j x) + realVec (residualQ I j) ⬝ᵥ centre exponent T := by
    rw [difference_eval]
    exact slack_eq I j p
  refine ⟨?_,?_,?_⟩
  · intro i
    rw [Projection.orientation,mult_eq I i p]
    exact hT I i x
  · intro j _
    rw [Projection.answer, answerQ]
    trans decide (0 < evalR t (differenceP E θ I j x) + realVec (residualQ I j) ⬝ᵥ centre exponent T)
    · rw [← eq j]
      exact decide_eq_decide.mpr sub_pos.symm
    split
    next hw =>
      rw [hw, show realVec (0 : D → ℚ) = 0 by funext k; simp [realVec], zero_dotProduct, add_zero]
      exact hs I j x
    next hw => exact (hA I j hw x).1
  · intro j hj
    rw [← sub_ne_zero,eq]
    by_cases hw : residualQ I j = 0
    · rw [hw, show realVec (0 : D → ℚ) = 0 by funext k; simp [realVec], zero_dotProduct, add_zero]
      let p₀ := Classical.choice (projection_exists I.property (off E θ x t) 0)
      have hz := slack_eq I j p₀
      rw [dotProduct_zero,add_zero,← difference_eval] at hz
      rw [← hz]
      exact sub_ne_zero.mpr ((hreal x).2 I.val I.property p₀ j hj)
    · exact (hA I j hw x).2

end
end ThresholdCounting.ProjectionGuard.Sparse2
