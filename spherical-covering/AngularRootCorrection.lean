module

public import AngularRootCell
public import AngularRootMiddleMass

@[expose] public section
noncomputable section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell
open Real Set Exterior
open Exterior.C16.Cone (diffAt)

variable {T x : ℝ}

lemma axis_middle (ht : T ∈ Icc (0:ℝ) 1) : axis 46 6.5 T ∈ Icc (-3.5:ℝ) 3.5 := by
  have ha : 0 ≤ ((46:ℕ):ℝ)*regularA 46 6.5 := by norm_num [regularA]
  have hs : 2.5 ≤ √6.5 := le_sqrt_of_sq_le (by norm_num)
  have hp := div_nonneg ha (sqrt_nonneg 6.5)
  refine ⟨(by norm_num : (-3.5:ℝ) ≤ 0).trans (mul_nonneg hp ht.1),
    (mul_le_of_le_one_right hp ht.2).trans ?_⟩
  rw [div_le_iff₀ (by positivity : 0 < √6.5)]
  norm_num [regularA] at hs ⊢
  linarith

private lemma two_charges (u a b : ℝ) : |u-a-b-u| ≤ |a|+|b| := by
  rw [show u-a-b-u = -(a+b) by ring,abs_neg]
  exact abs_add_le _ _

/-- The three small diagonal coefficients are charged against mass differences,
never against an inverse distance to the axis. -/
theorem correction_of_bounds (hb : proposal.Budgets 46 6.5) (ht : T ∈ Icc (0:ℝ) 1)
    (hm : |diffAt (axis 46 6.5 T) (angularM 46) x| ≤ 1000000)
    (hn : |diffAt (axis 46 6.5 T) (angularN 46) x| ≤ 1000000)
    (hmm : |diffAt (axis 46 6.5 T) (diffAt (axis 46 6.5 T) (angularM 46)) x| ≤ 1000000) :
    |proposal.D 46 6.5 T x - diffAt (axis 46 6.5 T) (diffAt (axis 46 6.5 T) (proposal.U 46 6.5 T)) x| ≤
      1e-8 ∧
    |proposal.E 46 6.5 T x - diffAt (axis 46 6.5 T) (proposal.V 46 6.5 T) x| ≤ 1e-8 := by
  have hr : Band.initial.Covers ((46:ℕ):ℝ) 6.5 := by norm_num [Band.Covers,Band.row]
  obtain ⟨hf,hg,hj⟩ := hb.bounds hr
  have hF := mul_le_mul (hf.val T ht) hmm (abs_nonneg _) (by norm_num)
  have hR : √6.5 ≤ 2.55 := sqrt_le_iff.mpr (by norm_num)
  have hG := mul_le_mul (mul_le_mul hR (hg.val T ht) (abs_nonneg _) (by norm_num))
    hn (abs_nonneg _) (by norm_num)
  have hJ := mul_le_mul (hj.val T ht) hm (abs_nonneg _) (by norm_num)
  constructor
  · apply (two_charges _ _ _).trans
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact (add_le_add hF hG).trans (by norm_num)
  · dsimp only [AngularBands.Data.E]
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul]
    exact hJ.trans (by norm_num)

theorem correction (hb : proposal.Budgets 46 6.5) (ht : T ∈ Icc (0:ℝ) 1)
    (hx : x ∈ Icc (-3.5:ℝ) 3.5) (hne : x ≠ axis 46 6.5 T) :
    |proposal.D 46 6.5 T x - diffAt (axis 46 6.5 T) (diffAt (axis 46 6.5 T) (proposal.U 46 6.5 T)) x| ≤
      1e-8 ∧
    |proposal.E 46 6.5 T x - diffAt (axis 46 6.5 T) (proposal.V 46 6.5 T) x| ≤ 1e-8 := by
  have ha := axis_middle ht
  exact correction_of_bounds hb ht (middleDiffM ha hx hne) (middleDiffN ha hx hne)
    (middleDiffMM ha hx hne)

end SphericalCovering.AngularLoss.AngularRoot.Cell
