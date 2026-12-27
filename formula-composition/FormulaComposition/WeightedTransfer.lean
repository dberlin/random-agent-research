module

public import FormulaComposition.Amplification
public import FormulaComposition.XorTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition

open Real Finset

variable {α X : Type} [Fintype X] {ε C D η : ℝ} {s : ℕ}

theorem abs_expUnif_le (f : X → ℝ) : |expUnif f| ≤ expUnif (fun x => |f x|) := by
  have h : |(Fintype.card X : ℝ)| = Fintype.card X := abs_of_nonneg (Nat.cast_nonneg _)
  rw [expUnif, abs_div, h]
  exact div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

/-- Transfer with an arbitrary dual density: the cost of the uniform error
is its L¹ norm, not its maximum. This applies also to centered predicates. -/
theorem weighted_transfer (ha : ApproxAt ε C) (hε : 0 ≤ ε)
    (out : Bool → ℝ) (hout : out = boolSign ∨ out = boolInd)
    (H : Formula α) (y : X → α → Bool) (g : X → ℝ) (hg : expUnif (fun x => |g x|) ≤ 1)
    (hD : C * Real.sqrt H.leaves ≤ D) (hη : 0 ≤ η)
    (hcorr : ∀ T : Finset α, (T.card : ℝ) ≤ D →
      |overlap (fun x => ∏ j ∈ T, boolSign (y x j)) g| ≤ η) :
    |overlap (fun x => out (H.eval (y x))) g| ≤ ε + exp D * η := by
  obtain ⟨I, c, hd, hn, he⟩ := ha α H out hout
  let h (x : X) := out (H.eval (y x))
  let w (T : Finset α) (x : X) := ∏ j ∈ T, boolSign (y x j)
  let p (x : X) := ∑ T ∈ I, c T * w T x
  have hp : |overlap p g| ≤ exp D * η := by
    unfold p
    rw [overlap_sum_left I (fun T x => c T * w T x)]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (hn.trans (exp_le_exp.mpr hD)) hη)
    rw [sum_mul]
    refine sum_le_sum fun T hT => ?_
    rw [overlap_scale, abs_mul]
    exact mul_le_mul_of_nonneg_left (hcorr T ((hd T hT).trans hD)) (abs_nonneg _)
  have herr : |overlap (fun x => h x - p x) g| ≤ ε := by
    refine (abs_expUnif_le _).trans ?_
    refine le_trans ?_ (mul_le_of_le_one_right hε hg)
    rw [← expUnif_mul]
    apply expUnif_mono
    intro x; rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (he (y x)) (abs_nonneg _)
  have hsum : overlap h g = overlap (fun x => h x - p x) g + overlap p g := by
    rw [← overlap_add]; simp
  change |overlap h g| ≤ _
  rw [hsum]
  exact (abs_add_le _ _).trans (add_le_add herr hp)

theorem weighted_cluster (ha : ApproxAt ε C) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (out : Bool → ℝ) (hout : out = boolSign ∨ out = boolInd)
    (f : Formula α) (a : X → α → Bool) (g : X → ℝ) (hg : expUnif (fun x => |g x|) ≤ 1)
    (hs : 1 ≤ s) (hc : C ≤ D) (hL : 6 * (f.leaves : ℝ) * C ^ 2 ≤ D ^ 2 * (s + 1 : ℝ))
    (hη : 0 ≤ η) (hcorr : ∀ L : Forest α s, (L.length : ℝ) ≤ D →
      |overlap (fun x => forestSign L (a x)) g| ≤ η) :
    |overlap (fun x => out (f.eval (a x))) g| ≤ ε + exp D * η := by
  obtain ⟨t, eq, ht⟩ := cluster_decomposition f hs
  let y : X → t.Port → Bool := fun x j => (t.label j).val.eval (a x)
  have e : ∀ x, f.eval (a x) = (t.outer id).eval (y x) := fun x =>
    (eq _).trans (t.eval_outer _ id (y x) (fun _ => rfl)).symm
  simp_rw [e]
  apply weighted_transfer ha hε out hout _ _ _ hg _ hη
  · intro T hT
    have hh := hcorr (T.toList.map t.label) (by simpa using hT)
    simpa only [forestSign_mapped, y] using hh
  · rw [Skeleton.leaves_outer]
    rcases ht with h | h
    · simpa [h.2] using hc
    have hsize : (t.size : ℝ) * (s + 1 : ℝ) ≤ 6 * (f.leaves : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right (s + 1) (Nat.le_succ t.size)).trans h.2
    have hh : (C * Real.sqrt t.size) ^ 2 ≤ D ^ 2 := by
      apply le_of_mul_le_mul_right _ (show (0 : ℝ) < s + 1 by positivity)
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
      exact (mul_le_mul_of_nonneg_left hsize (sq_nonneg C)).trans (by rwa [mul_comm (C ^ 2)])
    nlinarith [hC.trans hc]

end FormulaComposition
