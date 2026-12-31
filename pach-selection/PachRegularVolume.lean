module

public import PachRegularFrame
public import PachTetraCompact
public import PachSphericalSupport

@[expose] public section
noncomputable section
namespace PachSelection.Spherical.Tetra
open Finset Real Orthant

/-- The regular family including both singular endpoints. -/
def regular (r : ℝ) : Frame := regularFrame ((√(1+3*r)-√(1-r))/4) (√(1-r))

def regularVolume (r : ℝ) := chance univ (regular r)

lemma regular_continuous : Continuous regular := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold regular regularFrame
  split <;> fun_prop

lemma regular_gram {r : ℝ} (hr : r ∈ Set.Icc (-(1:ℝ)/3) 1) (i j : Index) :
    gram (regular r) i j = if i=j then 1 else r := by
  have hb := sq_sqrt (sub_nonneg.mpr hr.2)
  have hc := sq_sqrt (show 0 ≤ 1+3*r by linarith [hr.1])
  unfold regular
  rw [gram,regularFrame_eval]
  simp only [regularFrame,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq,mem_univ,ite_true]
  norm_num only [Nat.cast_ofNat]
  by_cases h : i = j
  · subst j; simp only [ite_true]; linarith only [hb,hc]
  · rw [ite_eq_right h,ite_eq_right (Ne.symm h)]; linarith only [hb,hc]

lemma regular_unit {r : ℝ} (hr : r ∈ Set.Icc (-(1:ℝ)/3) 1) : IsUnitFrame (regular r) :=
  fun i => by simpa using regular_gram hr i i

lemma regular_independent {r : ℝ} (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1) : LinearIndependent ℝ (regular r) := by
  apply regularFrame_independent (sqrt_pos.mpr (sub_pos.mpr hr.2))
  norm_num only [Nat.cast_ofNat]
  linarith only [sqrt_pos.mpr (show 0 < 1+3*r by linarith [hr.1])]

lemma regularVolume_continuous : ContinuousOn regularVolume (Set.Icc (-(1:ℝ)/3) 1) :=
  fun _ hr => ((chance_continuous univ (regular_unit hr).nonzero).comp
    regular_continuous.continuousAt).continuousWithinAt

lemma regularVolume_pos {r : ℝ} (hr : r ∈ Set.Ioo (-(1:ℝ)/3) 1) : 0 < regularVolume r :=
  independent_positive (regular_independent hr)

lemma regularVolume_left : regularVolume (-1/3) = 0 := by
  refine le_antisymm (not_lt.mp ?_) (chance_nonneg _ _)
  intro h
  obtain ⟨x,hx⟩ := (chance_positive (regular (-1/3))).mp h
  have hs := sum_pos (s := univ) (f := fun i => regular (-1/3) i ⬝ᵥ x)
    (fun i _ => hx i) univ_nonempty
  simp only [regular,regularFrame_eval,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,← mul_sum] at hs
  norm_num at hs; linarith only [hs]

lemma regularVolume_right : regularVolume 1 = 1/2 := by
  have he : gram (regular 1) = gram (Cluster.rows 2 0 0) := by
    funext i j
    rw [regular_gram (by norm_num : (1:ℝ) ∈ Set.Icc (-(1:ℝ)/3) 1)]
    have hz (a : Index) : Cluster.rows 2 0 0 a = Fin.cons 0 (Fin.cons 1 0) := by
      cases a using Fin.cases with
      | zero => simp [Cluster.rows]
      | succ a => cases a using Fin.cases <;> simp [Cluster.rows]
    simp [gram,hz,dotProduct,Fin.sum_univ_succ]
  exact (chance_congr univ he).trans (Cluster.initial 2)

/-- Every open volume level is attained away from both singular frames. -/
theorem regular_at_volume {p : ℝ} (hp : 0 < p) (hp' : p < 1/2) :
    ∃ r ∈ Set.Ioo (-(1:ℝ)/3) 1, regularVolume r = p := by
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : -(1:ℝ)/3 ≤ 1)
    regularVolume_continuous (show p ∈ Set.Icc (regularVolume (-1/3)) (regularVolume 1) by
      rw [regularVolume_left,regularVolume_right]; exact ⟨hp.le,hp'.le⟩)
  refine ⟨r,⟨hr.1.lt_of_ne ?_,hr.2.lt_of_ne ?_⟩,he⟩
  · intro h; subst r; exact hp.ne (regularVolume_left.symm.trans he)
  · intro h; subst r; exact hp'.ne (he.symm.trans regularVolume_right)

end PachSelection.Spherical.Tetra
