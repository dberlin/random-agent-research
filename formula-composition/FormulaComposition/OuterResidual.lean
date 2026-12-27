module

public import FormulaComposition.OuterProjection
public import FormulaComposition.SpectralRows
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.RandomOuter

open Real Finset

variable {X : Type} [Fintype X] [Nonempty X] {k D : ℕ} {R : Tables k X} {h : Bits k → Bool}

noncomputable def low (D : ℕ) (R : Tables k X) (h : Bits k → Bool) (x : Fin k → X) :=
  ∑ S : Finset (Fin k), if S.card < D then coeff (signed R h) R S * tensor R S x else 0

private theorem weighted_count (k : ℕ) :
    ∑ S : Finset (Fin k), (2 * exp (-16)) ^ S.card ≤ exp ((k : ℝ) / 20000) := by
  have hu : (univ : Finset (Fin k)).powerset = univ := by ext; simp
  have he : ∑ S : Finset (Fin k), (2 * exp (-16)) ^ S.card = (2 * exp (-16) + 1) ^ k := by
    simpa [hu] using (prod_add (s := (univ : Finset (Fin k))) (fun _ => 2 * exp (-16)) (fun _ => (1 : ℝ))).symm
  have hh : 2 * exp (-16) ≤ 1 / 20000 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (exp_pos _) (by norm_num), one_mul]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2)
      (by linarith [add_one_le_exp (1 : ℝ)] : 2 ≤ exp (1 : ℝ)) 16
    rw [← exp_nat_mul] at hp; norm_num at hp; linarith
  rw [he, div_eq_mul_one_div (k : ℝ), exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [add_one_le_exp (1 / 20000 : ℝ)]) _

theorem low_uniform (hd : (D : ℝ) ≤ 2 * (ratio * k)) (hs : Small D R h) (x : Fin k → X) :
    |low D R h x| ≤ exp (-(k : ℝ) / 2000) := by
  let b := lowCut k * exp (16 * D)
  have hb : 0 ≤ b := by unfold b lowCut; positivity
  have ht (S : Finset (Fin k)) : |tensor R S x| ≤ 2 ^ S.card := by
    rw [tensor, abs_prod]
    have hh (i : Fin k) : |centered (R i) (x i)| ≤ 2 :=
      (abs_sub _ _).trans (by rw [abs_boolSign]; linarith [bias_le_one (R i)])
    simpa using prod_le_prod₀ (s := S) (f := fun i => |centered (R i) (x i)|)
      (g := fun _ => (2 : ℝ)) (fun _ _ => abs_nonneg _) (fun i _ => hh i)
  have hi (S : Finset (Fin k)) :
      |if S.card < D then coeff (signed R h) R S * tensor R S x else 0| ≤
        b * (2 * exp (-16)) ^ S.card := by
    split
    · next hS =>
      rw [abs_mul]
      refine (mul_le_mul (hs S hS) (ht S) (abs_nonneg _) (exp_pos _).le).trans ?_
      unfold b
      rw [mul_pow, ← exp_nat_mul, mul_assoc, mul_left_comm (exp _), ← exp_add]
      refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) ?_) (exp_pos _).le
      exact one_le_exp_iff.mpr (by linarith [Nat.cast_lt (α := ℝ) |>.mpr hS])
    · rw [abs_zero]; positivity
  unfold low
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun S _ => hi S)).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (weighted_count k) hb).trans ?_
  unfold b lowCut
  rw [← exp_add, ← exp_add, exp_le_exp]
  unfold ratio at hd
  linarith [Nat.cast_nonneg (α := ℝ) k]

noncomputable def residual (D : ℕ) (R : Tables k X) (h : Bits k → Bool) (x : Fin k → X) :=
  (1 / 2 : ℝ) * (boolSign (h (output R x)) - low D R h x)

private theorem high_expansion (hr : Full R) (D : ℕ) (h : Bits k → Bool) (x : Fin k → X) :
    residual D R h x = ∑ S : Finset (Fin k),
      (if S.card < D then 0 else (1 / 2 : ℝ) * coeff (signed R h) R S) * tensor R S x := by
  have hp : 0 < likelihood R (output R x) := mul_pos (Nat.cast_pos.mpr Fintype.card_pos)
    (prod_pos (fun i _ => hr i _))
  have he : boolSign (h (output R x)) = density (signed R h) R x := by
    exact (mul_div_cancel_left₀ _ hp.ne').symm
  rw [residual, he, density_expansion hr, low, ← sum_sub_distrib, mul_sum]
  apply sum_congr rfl
  intro S _; split <;> ring

theorem residual_spectral (hr : Near R) (hd : ratio * k ≤ D) (h : Bits k → Bool) :
    Spectral D 6 R (residual D R h) := by
  refine ⟨fun S => if S.card < D then 0 else 1 / 2 * coeff (signed R h) R S,
    fun S hS => ite_eq_left hS, ?_, high_expansion (regular_of_bias ratio_pos.le ratio_le hd hr).full D h⟩
  refine le_trans (sum_le_sum fun S _ => ?_) (signed_energy hr hd h)
  dsimp only
  split <;> nlinarith [sq_nonneg (coeff (signed R h) R S)]

theorem spectral_raw {u : ℕ} {R : Tables k (Bits u)} {f : (Fin k → Bits u) → ℝ}
    (hf : Spectral D 6 R f) (T : Finset (Coord k u)) (ht : T.card < D) :
    overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) f = 0 := by
  obtain ⟨c, hc, _, he⟩ := hf
  rw [funext he, overlap_sum_right univ _ (fun S x => c S * tensor R S x)]
  apply sum_eq_zero
  intro S _
  by_cases hs : S.card < D
  · simp [hc S hs, overlap, expUnif_const]
  have h := tensor_raw R S T (ht.trans_le (le_of_not_gt hs))
  unfold overlap at h ⊢
  simp_rw [mul_left_comm _ (c S), expUnif_mul, h, mul_zero]

end FormulaComposition.Smooth.RandomOuter
