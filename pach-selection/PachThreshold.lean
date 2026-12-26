module
public import PachDefect

@[expose] public section
namespace PachSelection
open Matrix Finset

variable {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
  {B H : Fin d → Matrix (Fin d) (Fin d) ℝ} {v : Fin d → Fin d → ℝ}
  {γ a τ b : ℝ} {z w : Fin d → ℝ}

/-- Apply the trace cutoff to the actual projector average on the non-narrow
colors. The single-color eigenvalue threshold is a = η / d. -/
theorem pencil_nonnarrow_cut (hd : 0 < d) (hB : ∀ i, (B i).PosSemidef)
    (hH : ∀ i, (H i).PosSemidef) (hz : ∀ i, 0 < z i) (hγ : 0 < γ) (ha : 0 < a)
    (S : Finset (Fin d)) (hw : ∀ i ∈ S, 0 ≤ w i ∧ w i ≤ z i)
    (hs : ∑ i ∈ S, w i = (d : ℝ))
    (hr : ∀ i ∈ S, (weakCount (hH i).isHermitian a : ℝ) ≤ (d : ℝ) / 16)
    (hgap : τ < γ * a * d / 2) (hA : A.IsHermitian)
    (he : A = ∑ i, z i • (vecMulVec (v i) (v i) + γ • (H i + B i))) :
    8 * weakCount hA τ ≤ d := by
  let P := fun i => thinProjector (hH i).isHermitian a
  let E := ∑ i ∈ S, w i • P i
  have hE : E.PosSemidef := posSemidef_sum _ fun i hi =>
    (thinProjector_spec (hH i) a).1.smul (hw i hi).1
  have he' := pencil_projector_bound hB hH hz hγ a S hw he
  rw [hs] at he'
  have ht := weakCount_trace hA hE (mul_pos hγ ha).le
    (show 0 ≤ (d : ℝ)/2 by positivity) (by linarith : τ + γ * a * (d / 2 : ℝ) < γ * a * d) he'
  have hcost : E.trace ≤ d * ((d : ℝ) / 16) := by
    unfold E
    rw [trace_sum, ← hs, Finset.sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [trace_smul, smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ (hw i hi).1
    change (thinProjector (hH i).isHermitian a).trace ≤ _
    rw [(thinProjector_spec (hH i) a).2.2.1]
    exact (hr i hi).trans_eq (by rw [hs])
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hc : 8 * (weakCount hA τ : ℝ) ≤ d := by
    apply le_of_mul_le_mul_right _ hd'
    linarith
  exact_mod_cast hc

/-- The second price is paid by the spectral tail of the *unweighted*
projector average over all colors, not just the large-weight subfamily. -/
theorem pencil_many_large_cut (hd : 0 < d) (hB : ∀ i, (B i).PosSemidef)
    (hH : ∀ i, (H i).PosSemidef) (hz : ∀ i, 0 < z i) (hγ : 0 < γ) (ha : 0 < a)
    (hb : 0 < b) (S : Finset (Fin d)) (hw : ∀ i ∈ S, b ≤ z i)
    (hs : d ≤ 2 * S.card) (hgap : τ < γ * a * b * d * (3 / 8 : ℝ))
    (hA : A.IsHermitian) (he : A = ∑ i, z i • (vecMulVec (v i) (v i) + γ • (H i + B i))) :
    let E := (d : ℝ)⁻¹ • ∑ i, thinProjector (hH i).isHermitian a
    ∃ hE : E.IsHermitian, weakCount hA τ ≤
      (univ.filter fun i => 1 / 8 ≤ hE.eigenvalues (Tuple.sort hE.eigenvalues i)).card := by
  intro E
  let P := fun i => thinProjector (hH i).isHermitian a
  have hp (i) : (P i).PosSemidef := (thinProjector_spec (hH i) a).1
  have hE : E.PosSemidef := (posSemidef_sum univ (fun i _ => hp i)).smul (by positivity : 0 ≤ (d : ℝ)⁻¹)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have ht : 0 < γ * a * b := by positivity
  refine ⟨hE.isHermitian, weakCount_le_large hA hE.isHermitian (mul_pos ht hd').le
    (s := γ * a * b * S.card) ?_ ?_⟩
  · have hs' : (d : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_left hs' ht.le]
  · have he' := pencil_projector_bound (w := fun _ => b) hB hH hz hγ a S
      (fun i hi => ⟨hb.le, hw i hi⟩) he
    rw [← Finset.smul_sum, sum_const, nsmul_eq_mul, ← mul_smul, mul_comm (S.card : ℝ),
      ← mul_assoc] at he'
    have extra := (posSemidef_sum (univ \ S) (fun i _ => hp i)).smul ht.le
    change (A + _ • ((d : ℝ)⁻¹ • ∑ i, P i) - _).PosSemidef
    rw [mul_smul, smul_inv_smul₀ hd'.ne', ← sum_sdiff (subset_univ S), smul_add,
      ← add_assoc, add_right_comm, add_sub_right_comm]
    exact he'.add extra

end PachSelection
