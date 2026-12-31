module

public import LogMarginal
public import BallComparison
public import PachTheoremNine

@[expose] public section
noncomputable section
namespace PachSelection.LogLift
open ApexSection Finset Real MeasureTheory
variable {k : ℕ}

/-- Theorem 10, including the equality statement at an arbitrary displaced
    apex. In dimension one neither transverse nor marginal input is used. -/
theorem theorem10 (hk : 0 < k) (x : Fin (k+1) → V k) (p : V k) (hx : (ballAugment x).det ≠ 0) :
    (∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ ≤ ballKappa k * regularSolidAngle k ∧
      ((∏ i, ballConeVolume x i p) ^ (↑(k+1 : ℕ) : ℝ)⁻¹ = ballKappa k * regularSolidAngle k ↔
        p = 0 ∧ ApexRegular x) := by
  cases k with
  | zero => omega
  | succ m =>
    rcases m.eq_zero_or_pos with rfl|hm
    · exact ApexSection.apexProduct hk (fun h => False.elim (by omega))
        (fun h => False.elim (by omega)) x p hx
    exact ApexProfile.apex hm (marginal hm) (replacement (fun _ => BallSection.fejes_toth hm)) x p hx

/-- Theorem 9: exact geometric mean with incidence-independent normalization. -/
theorem vertex_mean (hk : 0 < k) (x : Fin (k+1) → V k) (hx : AffineIndependent ℝ x) :
    (∏ i, vertexSolidAngle x i) ^ (1/(↑(k+1 : ℕ):ℝ)) ≤ regularSolidAngle k ∧
      ((∏ i, vertexSolidAngle x i) ^ (1/(↑(k+1 : ℕ):ℝ)) = regularSolidAngle k ↔ ApexRegular x) := by
  have hp := ballKappa_pos hk
  obtain ⟨h,hiff⟩ := theorem10 hk x 0 (BodyCone.augmented_ne x hx)
  have hn : 0 ≤ ∏ i, ballConeVolume x i 0 := prod_nonneg fun _ _ => measureReal_nonneg
  unfold vertexSolidAngle
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,one_div,
    div_rpow hn (pow_pos hp (k+1)).le,pow_rpow_inv_natCast hp.le (Nat.succ_ne_zero k),
    div_le_iff₀ hp,div_eq_iff hp.ne',mul_comm (regularSolidAngle k)]
  exact ⟨h,hiff.trans (and_iff_right rfl)⟩

/-- The minimum clause of Theorem 9, with rigidity expressed on all vertices. -/
theorem vertex_minimum (hk : 0 < k) (x : Fin (k+1) → V k) (hx : AffineIndependent ℝ x) :
    (∃ i, vertexSolidAngle x i ≤ regularSolidAngle k) ∧
      ((∀ i, regularSolidAngle k ≤ vertexSolidAngle x i) ↔ ApexRegular x) := by
  have reg (h : ApexRegular x) (i) : vertexSolidAngle x i = regularSolidAngle k := by
    rw [vertexSolidAngle,ballConeVolume_regular hk h,div_eq_iff (ballKappa_pos hk).ne',mul_comm]
  have eq (h : ∀ i, regularSolidAngle k ≤ vertexSolidAngle x i) : ApexRegular x := by
    obtain ⟨hle,hiff⟩ := vertex_mean hk x hx
    have hp := regularSolidAngle_pos hk
    have hs := prod_le_prod₀ (s:=univ) (fun _ _ => hp.le) (fun i _ => h i)
    rw [prod_const,card_univ,Fintype.card_fin] at hs
    apply hiff.mp
    refine le_antisymm hle ?_
    rw [one_div]
    exact (pow_rpow_inv_natCast hp.le (Nat.succ_ne_zero k)).symm.trans_le
      (rpow_le_rpow (pow_nonneg hp.le _) hs (by positivity))
  refine ⟨?_,eq,fun h i => (reg h i).ge⟩
  by_contra! h
  exact (h 0).ne (reg (eq fun i => (h i).le) 0).symm

end PachSelection.LogLift
