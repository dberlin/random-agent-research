module

public import FaceLinearGain

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open GramLift Matrix Orthant FacetWeights FacetWeights.Clipped Finset Real
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

lemma interaction_entry (I : Finset ι) (i j : ↥I) :
    T.interaction I i j = T.weights.signedEntry i.val j.val := by
  simp only [interaction,Matrix.sub_apply,Matrix.one_apply,block,Matrix.of_apply,covariance,
    signedEntry,Subtype.val_inj]
  split <;> ring

lemma interaction_mass (I : Finset ι) (i : ↥I) :
    rowMass (T.interaction I) i = Layer.row T.weights.signedEntry I i.val := by
  rw [rowMass,Layer.row,← sum_coe_sort (s := I)]
  exact sum_congr rfl fun j _ => T.interaction_entry I i j

lemma interaction_size (I : Finset ι) (i : ↥I) :
    rowSize (T.interaction I) i = T.weights.sizeOn I i.val := by
  rw [rowSize,sizeOn,← sum_coe_sort (s := I)]
  simp only [T.interaction_entry]

lemma interaction_penalty (I : Finset ι) :
    T.weights.penalty I = 0.502*(∑ i, rowSize (T.interaction I) i^2) -
      0.10*(∑ i, rowSize (T.interaction I) i^3) := by
  simp only [penalty,squares,T.interaction_size,size_sq]
  exact congrArg₂ (fun x y : ℝ => 0.502*x-0.10*y)
    (sum_attach I (fun i => ∑ j ∈ I, T.weights.signedEntry i j^2)).symm
    (sum_attach I (fun i => T.weights.sizeOn I i^3)).symm

theorem angle_from_payment (hq : 4 ≤ q) (hqn : q ≤ n) (hδ : fraction n q ≤ 0.000000000001)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2) {I L : Finset ι} (hi : I.card = q) (hl : L ⊆ I)
    {t : ↥I → ℝ} (ht : ∀ i, 1 ≤ t i) (hl' : ∀ i : ↥I, i.val ∈ L → t i = 1)
    (hg : let g := (q:ℝ)*(1+s n-(q:ℝ)*s n)-t ⬝ᵥ block I T.weights.covariance *ᵥ t
          0 < g ∧ T.weights.penalty I < g + 0.0000002*T.weights.highMass I (T.weights.high I L)) :
    T.minimumAngle hqn < benchmark hqn := by
  let B := T.weights.high I L
  let J := univ.filter fun i : ↥I => i.val ∈ B
  have hb : B ⊆ L := filter_subset _ _
  have hm : (∑ i ∈ J, rowMass (T.interaction I) i) = T.weights.highMass I B := by
    simp only [J,sum_filter,T.interaction_mass,highMass]
    have hh : I.filter (fun i => i ∈ B) = B := by
      ext i
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨hl (hb h),h⟩⟩
    refine (sum_attach I (fun i => if i ∈ B then Layer.row T.weights.signedEntry I i else 0)).trans ?_
    rw [← sum_filter,hh]
  apply T.nonobtuse_boosted_angle (by omega) hqn hd hi ht (by norm_num : (0:ℝ) ≤ 0.0000002)
    (by norm_num) (linear_numbers hqn hδ).2 (J := J)
    (fun i hj => hl' i (hb (mem_filter.mp hj).2))
  · intro i hj
    rw [T.interaction_mass]
    exact (mem_filter.mp (mem_filter.mp hj).2).2
  obtain ⟨hr,hr'⟩ := regular_ratio hq hqn
  dsimp only at hg
  have hc := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hg.1.le hr')
  rw [boostedGain,Fintype.card_coe,hi,interaction,sub_sub_cancel]
  rw [T.interaction_penalty] at hg
  unfold interaction at hg hm
  unfold B at hm
  linarith only [hg.2,hc,hm]

end PachSelection.FacetSimplex
