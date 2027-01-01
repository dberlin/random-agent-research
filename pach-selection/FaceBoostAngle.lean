module

public import FaceBoostTrial
public import FaceRestrictedSmall

@[expose] public section
noncomputable section
namespace PachSelection.FacetSimplex
open GramLift Matrix Real Orthant FacetWeights Finset
variable {n q : ℕ} (T : FacetSimplex n)
local notation "ι" => Fin (n+2)

def interaction (I : Finset ι) := 1-block I T.weights.covariance

theorem nonobtuse_boosted_angle (hq : 2 ≤ q) (hqn : q ≤ n)
    (hd : ∀ i j, i ≠ j → T.dihedral i j ≤ π/2)
    {I : Finset ι} (hi : I.card = q) {t : ↥I → ℝ} (ht : ∀ i, 1 ≤ t i)
    {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.0000003) (hc : 1/(1+s n-(q:ℝ)*s n) ≤ 1+u)
    {J : Finset ↥I} (hl : ∀ i ∈ J, t i = 1) (hm : ∀ i ∈ J, 8*u ≤ rowMass (T.interaction I) i)
    (hg : 0 < boostedGain (T.interaction I) t (1+s n-(q:ℝ)*s n) u J) :
    T.minimumAngle hqn < benchmark hqn := by
  have hI : I.Nonempty := card_pos.mp (by omega)
  let : Nonempty ↥I := hI.to_subtype
  let X := T.interaction I
  have heq : 1-X = block I T.weights.covariance := sub_sub_cancel _ _
  have hp : (1-X).PosDef := by rw [heq]; exact block_posDef (T.gram_positive I (by omega))
  have hx : X.IsHermitian := by
    have h := hp.isHermitian.eq
    rw [conjTranspose_sub,conjTranspose_one] at h
    have hh := congrArg (fun A : Matrix (↥I) (↥I) ℝ => 1-A) h
    simpa only [IsHermitian,sub_sub_cancel] using hh
  have hz (i : ↥I) : X i i = 0 := by simp [X,interaction,block,covariance]
  have hn (i j : ↥I) : 0 ≤ X i j := by
    by_cases e : i.val = j.val
    · rw [Subtype.ext e,hz]
    have ht' : 0 ≤ T.weights.x i.val j.val := neg_nonneg.mpr
      ((T.dihedral_nonobtuse _ _).mp (hd _ _ e))
    have hij : i ≠ j := fun h => e (congrArg Subtype.val h)
    simpa only [X,interaction,Matrix.sub_apply,Matrix.one_apply_ne hij,block,of_apply,covariance,
      ite_eq_right e,zero_sub,neg_neg] using ht'
  have hb := block_posDef (regular_positive (show I.card < n+2 by omega))
  have he : (1:↥I → ℝ) ⬝ᵥ block I (regular n) *ᵥ (1:↥I → ℝ) =
      (Fintype.card (↥I):ℝ)*(1+s n-(q:ℝ)*s n) := by
    rw [regular_block_eq,reference_energy,Fintype.card_coe,hi]
  have hr : 0 < 1+s n-(q:ℝ)*s n := by
    have h : (q:ℝ) ≤ n := by exact_mod_cast hqn
    unfold s; field_simp; linarith only [h]
  have hr' : 1+s n-(q:ℝ)*s n ≤ 1 := by
    have h : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    linarith only [le_mul_of_one_le_left (show 0 ≤ s n by unfold s; positivity) h]
  obtain ⟨v,hv,hs⟩ := boosted_trial hx hp hn hz hb (by simp [block,regular])
    hr hr' hu hu' hc he ht hl hm
  have hlog := hg.trans_le hs
  have h₁ := trial_pos hp hv
  have h₂ := trial_pos hb (u := 1) (fun _ => le_rfl)
  rw [Real.log_div h₁.ne' h₂.ne',sub_pos] at hlog
  have hstrict : trial (block I (regular n)) 1 < trial (1-X) v :=
    lt_of_not_ge fun h => hlog.not_ge (Real.log_le_log h₁ h)
  rw [heq] at hstrict
  rw [benchmark_eq hqn hi]
  exact (T.minimum_le hqn hi).trans_lt (T.angle_of_trial (by omega) (by omega)
    (fun i => zero_lt_one.trans_le (hv i)) hstrict)

end PachSelection.FacetSimplex
