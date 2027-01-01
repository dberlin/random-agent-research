module

public import PachRefinePhysical
public import PachRefineCutCost
public import PachRefineEnlarge

/-! One simultaneous law for a fixed sample and a fixed own-color center.
The same law supplies the small mean, scalar projection, and norm tests. -/

@[expose] public section
noncomputable section
namespace PachSelection.Refine
open MeasureTheory Finset Metric WithLp Module Matrix
open scoped InnerProductSpace
variable {d : ℕ} {a c r s P : ℝ}
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "M" => Matrix (Fin d) (Fin d) ℝ

def testProjection (D : M) (i : Fin d) (s : ℝ) (x : E) : ShiftSpace i →ₗ[ℝ] ℝ :=
  ((InnerProductSpace.toDual ℝ E) x).toLinearMap.comp (s • lightRows D i)

lemma test_bound (D : M) (i : Fin d) (hd : 4 ≤ (d:ℝ)) (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1)
    (row : ∀ j, ‖toLp 2 (D j)‖ ≤ (d:ℝ)) {x : E} (hx : ‖x‖ ≤ 1)
    (hs : s ∈ Set.Icc (0:ℝ) 2) {z : ShiftSpace i} (hz : z ∈ domain i a c) :
    |testProjection D i s x z| ≤ (d:ℝ)^3 := by
  change |⟪x,s • lightRows D i z⟫_ℝ| ≤ _
  have sum : ‖lightRows D i z‖ ≤ (d:ℝ)^2 := by
    rw [lightRows_apply]
    refine (norm_sum_le _ _).trans ?_
    have card : Fintype.card {j // j ≠ i} ≤ d := by
      simp
    calc
      _ ≤ ∑ _j : {l // l ≠ i}, (d:ℝ) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_smul,Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) ((slice_coord ha hac hz j).1.trans hc)).trans (row j)
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,sq]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (Nat.cast_nonneg _)
  rw [← Real.norm_eq_abs]
  refine (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hx).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1,show (d:ℝ)^3 = (d:ℝ)*(d:ℝ)^2 by ring]
  exact mul_le_mul (hs.2.trans (by linarith)) sum (norm_nonneg _) (Nat.cast_nonneg _)

lemma shift_law (D : M) (i : Fin d) (n : ℕ) (hd : 4 ≤ (d:ℝ))
    (ha : 0 < a) (hac : a < c) (hc : c ≤ 1)
    (hr : 2 ≤ r*d) (hr' : r ≤ 1) (hs : s ∈ Set.Icc (0:ℝ) 2)
    (row : ∀ j, ‖toLp 2 (D j)‖ ≤ (d:ℝ)) (energy : ∑ l, ‖toLp 2 (D l)‖^2 ≤ P)
    (paid : 4*(d:ℝ)^13 ≤ 2^n) {x : E} (hx : ‖x‖ ≤ r) :
    ∃ μ : Measure (ShiftSpace i), IsProbabilityMeasure μ ∧
      (∀ᵐ z ∂μ, z ∈ domain i a c ∧ |⟪x,s • lightRows D i z⟫_ℝ| ≤ r^2/d ∧
        ‖lightRows D i z‖^2 ≤ budget n d c P) ∧
      ‖∫ z, z ∂μ‖ ≤ (d:ℝ)^(-3:ℤ) ∧
      μ ≤ ENNReal.ofReal (2*((d:ℝ)^12/volume.real (domain i a c))) • volume := by
  have dp : 0 < (d:ℝ) := by linarith
  have rp : 0 < r := pos_of_mul_pos_left (by linarith : 0 < r*d) dp.le
  have card : Fintype.card {j // j ≠ i} + 1 = d := by
    change Fintype.card {j : Fin d // ¬ j = i} + 1 = d
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq,Fintype.card_fin]
    have : 4 ≤ d := by exact_mod_cast hd
    omega
  have rank : 0 < finrank ℝ (ShiftSpace i) := by
    rw [finrank_euclideanSpace]
    have : 4 ≤ d := by exact_mod_cast hd
    omega
  have hR : domain i a c ⊆ closedBall 0 (d:ℝ) := by
    rw [← show (Fintype.card {j // j ≠ i}:ℝ)+1 = d by exact_mod_cast card]
    exact slice_radius ha.le hac.le hc
  have hq : IsCompact (domain i a c) := slice_compact
  have zero : 0 ∈ interior (domain i a c) := slice_interior ha hac
  have hv : 0 < volume.real (domain i a c) :=
    ENNReal.toReal_pos (volume.measure_pos_of_nonempty_interior ⟨0,zero⟩).ne' hq.measure_lt_top.ne
  exact supported_shift (testProjection D i s x) rank hq slice_convex zero slice_centered hR
    (fun _ hz => test_bound D i hd ha.le hac.le hc row (hx.trans hr') hs hz)
    (show 0 < r^2/d by positivity) (show 0 < (d:ℝ)^(-3:ℤ) by positivity)
    (by positivity) (cut_cost hd hr hv)
    (G:={z | ‖lightRows D i z‖^2 ≤ budget n d c P})
    (isClosed_le ((lightRows D i).continuous_of_finiteDimensional.norm.pow 2) continuous_const)
    (cut_tail hv dp.le paid (physical_good D i n rank ha hac.le energy) measureReal_nonneg)

end PachSelection.Refine
