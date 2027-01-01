module

public import CodeDecoder
public import CodeLayers

@[expose] public section
open MeasureTheory ProbabilityTheory Set
open scoped RealInnerProductSpace

namespace GaussianOrthoplex

variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "I" => Fin (2 * d)

theorem signedONB_unit {u : I → E} (hs : IsSignedONB u) : ∀ i, ‖u i‖ = 1 := by
  obtain ⟨b, e, he⟩ := hs
  intro i
  obtain ⟨⟨k, s⟩, rfl⟩ := e.surjective i
  rw [he]
  split <;> simp only [norm_neg, b.orthonormal.1]

theorem exists_signedONB (d : ℕ) :
    ∃ u : Fin (2 * d) → EuclideanSpace ℝ (Fin d), IsSignedONB u := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let e : Fin d × Bool ≃ Fin (2 * d) := Fintype.equivOfCardEq (by simp [Nat.mul_comm])
  let u (i : Fin (2 * d)) := if (e.symm i).2 then -b (e.symm i).1 else b (e.symm i).1
  exact ⟨u, b, e, fun k s => by simp only [u, Equiv.symm_apply_apply]⟩

/-- Optimum over all measurable deterministic decision rules. -/
noncomputable def bestDecoding (u : I → E) (a : ℝ) : ℝ :=
  sSup {p : ℝ | ∃ D : E → I, Measurable D ∧ decodeSuccess u a D = p}

variable [NeZero d]

theorem bestDecoding_eq {u : I → E} (hu : ∀ i, ‖u i‖ = 1) {a : ℝ} (ha : 0 < a) :
    bestDecoding u a = (Real.exp (-(a ^ 2) / 2) / (2 * d)) * codeMoment u a :=
  (maximum_decoding_identity hu ha).csSup_eq

theorem bestDecoding_comparison_of_moments {u v : I → E} (hu : ∀ i, ‖u i‖ = 1)
    (hsv : IsSignedONB v) {a : ℝ} (ha : 0 < a)
    (hm : codeMoment u a ≤ codeMoment v a ∧ (codeMoment u a = codeMoment v a ↔ IsSignedONB u)) :
    bestDecoding u a ≤ bestDecoding v a ∧ (bestDecoding u a = bestDecoding v a ↔ IsSignedONB u) := by
  rw [bestDecoding_eq hu ha, bestDecoding_eq (signedONB_unit hsv) ha]
  have hd : 0 < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hp : 0 < Real.exp (-(a ^ 2) / 2) / (2 * d) :=
    div_pos (Real.exp_pos _) (mul_pos zero_lt_two hd)
  exact ⟨mul_le_mul_of_nonneg_left hm.1 hp.le, (mul_right_inj' hp.ne').trans hm.2⟩

end GaussianOrthoplex
