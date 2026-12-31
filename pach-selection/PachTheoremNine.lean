module

public import ApexSectionAll
public import ApexProductOne
public import PachBodyChart

@[expose] public section
noncomputable section
namespace PachSelection
open MeasureTheory Real Finset ApexGap ApexSection
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => EuclideanSpace ℝ (Fin k)

def vertexSolidAngle (x : ι → E) (i : ι) := ballConeVolume x i 0 / ballKappa k

/-- Theorem 9. Divide each of the actual untranslated sector volumes by
the ambient ball volume before taking the geometric mean. -/
theorem theorem9 (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) (x : ι → E) (hx : AffineIndependent ℝ x) :
    (∏ i, vertexSolidAngle x i) ^ (1/(↑(k+1 : ℕ):ℝ)) ≤ regularSolidAngle k ∧
      ((∏ i, vertexSolidAngle x i) ^ (1/(↑(k+1 : ℕ):ℝ)) = regularSolidAngle k ↔ ApexRegular x) := by
  have hp := ballKappa_pos hk
  obtain ⟨h,hiff⟩ := apexProduct hk pl ft x 0 (BodyCone.augmented_ne x hx)
  have hn : 0 ≤ ∏ i, ballConeVolume x i 0 := prod_nonneg fun _ _ => measureReal_nonneg
  unfold vertexSolidAngle
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,one_div,
    div_rpow hn (pow_pos hp (k+1)).le,
    pow_rpow_inv_natCast hp.le (Nat.succ_ne_zero k),div_le_iff₀ hp,div_eq_iff hp.ne',
    mul_comm (regularSolidAngle k)]
  exact ⟨h,hiff.trans (and_iff_right rfl)⟩

/-- The minimum is strictly below the benchmark for every irregular
simplex. A regular simplex realizes that benchmark at every vertex. -/
theorem theorem9_min (hk : 0 < k) (pl : 2 ≤ k → PrekopaLeindler k)
    (ft : 3 ≤ k → FejesToth (k-1)) (x : ι → E) (hx : AffineIndependent ℝ x) :
    (∃ i, vertexSolidAngle x i ≤ regularSolidAngle k) ∧
      ((∀ i, regularSolidAngle k ≤ vertexSolidAngle x i) ↔ ApexRegular x) := by
  have hr (h : ApexRegular x) (i : ι) : vertexSolidAngle x i = regularSolidAngle k := by
    rw [vertexSolidAngle,ballConeVolume_regular hk h,div_eq_iff (ballKappa_pos hk).ne',mul_comm]
  have he : (∀ i, regularSolidAngle k ≤ vertexSolidAngle x i) → ApexRegular x := by
    intro h
    obtain ⟨hle,hiff⟩ := theorem9 hk pl ft x hx
    have hp := regularSolidAngle_pos hk
    have hs := prod_le_prod₀ (s := univ) (fun _ _ => hp.le) (fun i _ => h i)
    rw [prod_const,card_univ,Fintype.card_fin] at hs
    apply hiff.mp
    refine le_antisymm hle ?_
    rw [one_div]
    exact (pow_rpow_inv_natCast hp.le (Nat.succ_ne_zero k)).symm.trans_le
      (rpow_le_rpow (pow_nonneg hp.le _) hs (by positivity))
  refine ⟨?_,he,fun h i => (hr h i).ge⟩
  by_contra! h
  exact (h 0).ne (hr (he fun i => (h i).le) 0).symm

lemma vertexSolidAngle_one (x : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (hx : AffineIndependent ℝ x) (i : Fin 2) : vertexSolidAngle x i = 1/2 := by
  have hb : ballKappa 1 = 2 := by
    rw [ballKappa_eq (by decide : 0 < 1),pow_one,Nat.cast_one,
      Gamma_add_one (by norm_num : (1:ℝ)/2 ≠ 0),Gamma_one_half_eq]
    field_simp
  rw [vertexSolidAngle,ballConeVolume_interval_center x (BodyCone.augmented_ne x hx),hb]

end PachSelection
