module

public import FaceLinearTransfer

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open GramLift.Rounding Matrix Orthant FacetWeights FacetWeights.Clipped Finset Real
variable {n q : ℕ} (T : FacetSimplex n)

theorem linear_heavy (hq : 4 ≤ q) (hqn : q ≤ n) (hδ : fraction n q ≤ 0.000000000001)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) (hX : T.weights.LightMass q)
    (hw : ∃ i, 0.001 < (q:ℝ)*T.weights.w i) : T.minimumAngle hqn < benchmark hqn := by
  obtain ⟨C⟩ := exists_clipped T.weights (by omega : 0 < q) hqn
  obtain ⟨L,hl,hc,hm⟩ := C.maximal hqn
  let I := C.heavy ∪ L
  let t := restrictTo I (C.lengths L)
  have hi : I.card = q := block_count hl hc hqn
  have hn := T.nonnegative_signed hd
  have hg := rounded_gain hq hqn (hδ.trans (by norm_num)) hn hX hw hl hc hm (T.unit_rows hqn hn hi.le)
  have he := C.saving_block hl
  dsimp only at hg he
  change (I.card:ℝ)-t ⬝ᵥ block I T.weights.covariance *ᵥ t = C.saving (bits L) at he
  rw [hi] at he
  refine T.angle_from_payment hq hqn hδ hd hi (L := L) subset_union_right (t := t)
    (C.selected_length hl) ?_ ?_
  · intro i h
    change C.lengths L i.val = 1
    rw [C.light_length (hl h),bits,ite_eq_left h]
  dsimp only
  rw [show (q:ℝ)*(1+s n-(q:ℝ)*s n)-t ⬝ᵥ block I T.weights.covariance *ᵥ t =
    C.saving (bits L)-(q:ℝ)*(q-1)*s n by rw [← he]; ring]
  exact hg

end PachSelection.FacetSimplex
