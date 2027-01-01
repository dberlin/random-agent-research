module

public import FacePolarReindex
public import FaceSmallTrial

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open GramLift PolarComparison FacetWeights Orthant Finset
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

/-- A trial of the section functional can be submitted on the original
finite set of labels, without reordering the simplex or its normals. -/
theorem angle_of_trial {I : Finset ι} (hl : 2 ≤ I.card) (hc : I.card ≤ n) {t : ↥I → ℝ}
    (ht : ∀ i, 0 < t i) (h : trial (block I (regular n)) 1 < trial (block I T.weights.covariance) t) :
    T.internalAngle I < regularAngle I := by
  let m := I.card-1
  have hcard : I.card = m+1 := by unfold m; omega
  have hm : 0 < m := by omega
  let e : ↥I ≃ Fin (m+1) := Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_fin,hcard])
  have hs : 0 ≤ s n := by unfold s; positivity
  have hr : 0 < 1+s n-(Fintype.card (Fin (m+1)):ℝ)*s n := by
    rw [Fintype.card_fin,← hcard]
    have hh : (I.card:ℝ) ≤ n := by exact_mod_cast hc
    unfold s
    field_simp
    linarith only [hh]
  have he : (block I (regular n)).submatrix e.symm e.symm = referenceGram (Fin (m+1)) (s n) := by
    rw [regular_block_eq]
    ext i j; simp [referenceGram]
  rw [T.internalAngle_eq]
  have hc' : I.card < n+2 := by omega
  exact trial_probability hm (T.gram_positive I hc') (regular_positive hc') e hs hr he ht h

/-- Restricted signed, small-area branch of the higher-codimension angle
criterion. The hypotheses quantify only over the given simplex. -/
theorem restricted_small_minimum (hq : 4 ≤ q) (hqn : q ≤ n)
    (hw : ∀ i, (q:ℝ)*T.weights.w i ≤ 0.001)
    (hx : Restricted q 0.0001 T.weights.signedEntry) :
    T.minimumAngle hqn ≤ benchmark hqn ∧ (T.minimumAngle hqn = benchmark hqn ↔ T.Regular) := by
  by_cases h : T.Regular
  · exact ⟨(T.minimum_regular hqn h).le,⟨fun _ => h,T.minimum_regular hqn⟩⟩
  obtain ⟨I,hi,ht⟩ := T.weights.restricted_small_trial hw hq hqn hx (T.nonflat h)
  have hs : T.minimumAngle hqn < benchmark hqn := by
    rw [benchmark_eq hqn hi]
    exact (T.minimum_le hqn hi).trans_lt (T.angle_of_trial (by omega) (by omega)
      (fun _ => zero_lt_one) ht)
  exact ⟨hs.le,⟨fun e => (hs.ne e).elim,T.minimum_regular hqn⟩⟩

end PachSelection.FacetSimplex
