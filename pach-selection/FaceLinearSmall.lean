module

public import FaceLinearSmallGain
public import FaceLinearTransfer
public import FaceNonobtuseQuadratic

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open GramLift Finset Orthant Real FacetWeights FacetWeights.Clipped
variable {n q : ℕ} (T : FacetSimplex n)

theorem linear_small (hq : 4 ≤ q) (hqn : q ≤ n) (hδ : fraction n q ≤ 0.000000000001)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) (hX : T.weights.LightMass q)
    (hne : ¬T.Regular) (hw : ∀ i, (q:ℝ)*T.weights.w i ≤ 0.001) :
    T.minimumAngle hqn < benchmark hqn := by
  have hq' : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  let m := 0.001/(q:ℝ)
  have hm (i) : T.weights.w i ≤ m := (le_div_iff₀ hq').mpr (by rw [mul_comm]; exact hw i)
  have he : (q:ℝ)*m ≤ 0.001 := le_of_eq (mul_div_cancel₀ _ hq'.ne')
  obtain ⟨I,Z,hi,hz,hs,hy,hv⟩ := T.weights.small_weight_selector hm hq he (T.nonflat hne)
  have hn := T.nonnegative_signed hd
  have hl := T.weights.low_rows hn (I := I) (L := I) (Subset.refl _) (Subset.refl _)
  rcases eq_empty_or_nonempty (T.weights.high I I) with hb|hb
  · rw [hb,sdiff_empty] at hl
    have ht := T.weights.local_small_trial hm hq hqn he hi hz hs hy hv
      (fun i h => (hl i h).trans (by norm_num))
    rw [benchmark_eq hqn hi]
    exact (T.minimum_le hqn hi).trans_lt (T.angle_of_trial (by omega) (by omega) (fun _ => zero_lt_one) ht)
  have hh := T.weights.subcollection_squares hm hq he hi sdiff_subset hz hy hv hl
  have hg := T.weights.small_gain hq hi hδ hX hn hb hz hs hh
  refine T.angle_from_payment hq hqn hδ hd hi (L := I) (Subset.refl _) (t := 1)
    (fun _ => le_rfl) (fun _ _ => rfl) ?_
  have ht := T.weights.unit_energy_gain I
  rw [Fintype.card_coe,hi] at ht
  dsimp only
  rw [ht]
  exact ⟨by linarith only [hz,hs],hg⟩

end PachSelection.FacetSimplex
