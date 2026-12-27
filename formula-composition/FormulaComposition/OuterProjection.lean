module

public import FormulaComposition.OuterConcentration
public import FormulaComposition.DualEnergy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.RandomOuter

open Real Finset

variable {X : Type} [Fintype X] [Nonempty X] {k D : ℕ} {R : Tables k X}

noncomputable def ratio : ℝ := 1 / 1000000

theorem ratio_pos : 0 < ratio := by norm_num [ratio]
theorem ratio_le : ratio ≤ 1 := by norm_num [ratio]

def Near (R : Tables k X) : Prop := ∀ i, |bias (R i)| ≤ ratio / 2

noncomputable def likelihood (R : Tables k X) (z : Bits k) : ℝ := Fintype.card (Bits k) * law R z
noncomputable def signed (R : Tables k X) (h : Bits k → Bool) (z : Bits k) :=
  likelihood R z * boolSign (h z)

theorem likelihood_bound (hr : Near R) (z : Bits k) : |likelihood R z| ≤ exp (ratio * k) := by
  have hc : (Fintype.card (Bits k) : ℝ) = ∏ _i : Fin k, (2 : ℝ) := by simp [Bits]
  rw [likelihood, hc, law, ← prod_mul_distrib, abs_prod, mul_comm ratio, exp_nat_mul]
  have h (i) : |2 * mass (R i) (z i)| ≤ exp ratio := by
    have hp : 0 ≤ mass (R i) (z i) := expUnif_nonneg fun _ => by split <;> norm_num
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * mass (R i) (z i)), mass_identity]
    cases z i <;> norm_num [boolSign] <;>
      linarith [(abs_le.mp (hr i)).1, (abs_le.mp (hr i)).2, ratio_pos, add_one_le_exp ratio]
  simpa using prod_le_prod₀ (s := univ) (f := fun i => |2 * mass (R i) (z i)|)
    (g := fun _ => exp ratio) (fun _ _ => abs_nonneg _) (fun i _ => h i)

theorem signed_energy (hr : Near R) (hd : ratio * k ≤ D) (h : Bits k → Bool) :
    ∑ S, coeff (signed R h) R S ^ 2 ≤ exp (6 * D) := by
  have hreg := regular_of_bias ratio_pos.le ratio_le hd hr
  have hs : expUnif (fun z => signed R h z ^ 2) ≤ (2 : ℝ) ^ (2 * (2 : ℝ) * D) := by
    apply expUnif_le_const
    intro z
    rw [← sq_abs, signed, abs_mul, abs_boolSign, mul_one]
    refine (pow_le_pow_left₀ (abs_nonneg _) (likelihood_bound hr z) 2).trans ?_
    rw [← exp_nat_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), exp_le_exp]
    push_cast
    nlinarith [log_two_gt_d9, Nat.cast_nonneg (α := ℝ) D]
  convert hreg.coeff_energy (by norm_num : (0 : ℝ) ≤ 2) hs using 2; norm_num

private theorem freq_abs (hr : Near R) (i : Fin k) (b : Bool) : |frequency (R i) b| ≤ 2 := by
  have hp : 1 / 2 ≤ 2 * mass (R i) b := by
    rw [mass_identity]; cases b <;> norm_num [boolSign] <;>
      linarith [(abs_le.mp (hr i)).1, (abs_le.mp (hr i)).2, ratio_le]
  have hpos : 0 < 2 * mass (R i) b := by linarith
  rw [frequency, abs_div, abs_boolSign, abs_of_pos hpos, div_le_iff₀ hpos]; linarith

private theorem low_coeff_tail (hr : Near R) (hd : (D : ℝ) ≤ 2 * (ratio * k))
    (S : Finset (Fin k)) (hs : S.card < D) :
    prob (fun h : Bits k → Bool => lowCut k < |coeff (signed R h) R S|) ≤ cost k := by
  let f (z : Bits k) := likelihood R z * ∏ i ∈ S, frequency (R i) (z i)
  have he (h : Bits k → Bool) : coeff (signed R h) R S = overlap f (fun z => boolSign (h z)) := by
    unfold coeff overlap signed f
    congr 1; funext z; ring
  simp_rw [he]
  apply weighted_sign_tail
  intro z
  have hprod : |∏ i ∈ S, frequency (R i) (z i)| ≤ exp (S.card * (1 : ℝ)) := by
    rw [abs_prod, exp_nat_mul]
    have ht := prod_le_prod₀ (s := S) (f := fun i => |frequency (R i) (z i)|)
      (g := fun _ => exp 1) (fun _ _ => abs_nonneg _)
      (fun i _ => (freq_abs hr i _).trans (by linarith [add_one_le_exp (1 : ℝ)]))
    simpa using ht
  unfold f; rw [abs_mul]
  refine (mul_le_mul (likelihood_bound hr z) hprod (abs_nonneg _) (exp_pos _).le).trans ?_
  rw [← exp_add, exp_le_exp]
  unfold ratio at *
  linarith [Nat.cast_lt (α := ℝ) |>.mpr hs, Nat.cast_nonneg (α := ℝ) k]

def Small (D : ℕ) (R : Tables k X) (h : Bits k → Bool) : Prop :=
  ∀ S : Finset (Fin k), S.card < D → |coeff (signed R h) R S| ≤ lowCut k

theorem small_tail (hr : Near R) (hd : (D : ℝ) ≤ 2 * (ratio * k)) (hk : 10000 ≤ k) :
    prob (fun h => ¬ Small D R h) ≤ exceptional k := by
  let I := univ.filter (fun S : Finset (Fin k) => S.card < D)
  have hb := prob_union I (fun S h => lowCut k < |coeff (signed R h) R S|)
    _ (fun S hS => low_coeff_tail hr hd S (mem_filter.mp hS).2)
  refine le_trans (prob_mono ?_) (hb.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_univ I)) (by unfold cost; positivity)).trans (all_support_cost hk)))
  intro h hbad
  by_contra hh
  exact hbad fun S hs => le_of_not_gt fun he => hh ⟨S, mem_filter.mpr ⟨mem_univ _, hs⟩, he⟩

end FormulaComposition.Smooth.RandomOuter
