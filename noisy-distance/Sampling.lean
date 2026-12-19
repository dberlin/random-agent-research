module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Noise
noncomputable section
open Finset Real

variable {X H : Type} [Fintype X] [Fintype H]

/-- After centering, the linear term in the exponential estimate cancels. -/
private theorem centered_mgf (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (v : X → ℝ) (hv : ∀ x, |v x| ≤ 1) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    ∑ x, w x * exp (t * (v x - ∑ y, w y * v y)) ≤ exp (4 * t ^ 2) := by
  let μ := ∑ y, w y * v y
  have hμ : |μ| ≤ 1 := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hs.le)
    intro x _
    rw [abs_mul, abs_of_nonneg (hw x)]
    exact mul_le_of_le_one_right (hw x) (hv x)
  have hzero : ∑ x, w x * (v x - μ) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, μ, sub_self]
  calc
    _ ≤ ∑ x, (w x * (4 * t ^ 2 + 1) + t * (w x * (v x - μ))) := by
      refine sum_le_sum fun x _ => ?_
      have hdev : |v x - μ| ≤ 2 := (abs_sub _ _).trans (by linarith [hv x])
      have harg : |t * (v x - μ)| ≤ 1 := by
        rw [abs_mul]
        exact (mul_le_mul ht hdev (abs_nonneg _) (by norm_num)).trans (by norm_num)
      have hsq : (t * (v x - μ)) ^ 2 ≤ 4 * t ^ 2 := by
        rw [mul_pow, mul_comm (4 : ℝ)]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg t)
        have h := sq_le_sq.mpr (show |v x - μ| ≤ |(2 : ℝ)| by simpa using hdev)
        norm_num at h
        exact h
      have h := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le harg)
      calc
        _ ≤ w x * (4 * t ^ 2 + 1 + t * (v x - μ)) :=
          mul_le_mul_of_nonneg_left (by change exp (t * (v x - μ)) ≤ _; linarith) (hw x)
        _ = _ := by ring
    _ = 4 * t ^ 2 + 1 := by rw [sum_add_distrib, ← sum_mul, ← mul_sum, hzero, hs]; ring
    _ ≤ _ := add_one_le_exp _

private theorem product_sum (m : ℕ) (f : X → ℝ) :
    (∑ d : Fin m → X, ∏ i, f (d i)) = (∑ x, f x) ^ m := by
  simpa only [prod_const, card_univ, Fintype.card_fin] using
    (Fintype.prod_sum (κ := fun _ : Fin m => X) (fun _ x => f x)).symm

/-- Independence here is just the distributive law over a finite product. -/
private theorem sample_mgf (m : ℕ) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (v : X → ℝ) (hv : ∀ x, |v x| ≤ 1) (t : ℝ) (ht : |t| ≤ 1 / 2) :
    ∑ d : Fin m → X, (∏ i, w (d i)) * exp (t * ∑ i, (v (d i) - ∑ y, w y * v y)) ≤
      exp (m * (4 * t ^ 2)) := by
  rw [exp_nat_mul]
  simp only [mul_sum, exp_sum, ← prod_mul_distrib]
  rw [product_sum m (fun x => w x * exp (t * (v x - ∑ y, w y * v y)))]
  exact pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hw x) (exp_pos _).le)
    (centered_mgf w hw hs v hv t ht) m

/-- The sample budget makes even the sum over all hypotheses and both signs
strictly smaller in expectation than a single exponential at the error threshold. -/
private theorem sampling_budget {p u m : ℕ} (hc : Fintype.card H ≤ 2 ^ p) (hu : 0 < u)
    (hm : 16 * (p + 1) * u ^ 2 ≤ m) :
    let t := 1 / (8 * (u : ℝ))
    Fintype.card H * (2 * exp (m * (4 * t ^ 2))) < exp (t * (m * (1 / (u : ℝ)))) := by
  intro t
  have hu' : 0 < (u : ℝ) := by exact_mod_cast hu
  have hsize : (p : ℝ) + 1 ≤ (m : ℝ) / (16 * (u : ℝ) ^ 2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [← mul_assoc, mul_comm _ (16 : ℝ)]
    exact_mod_cast hm
  have hcount : (Fintype.card H : ℝ) * 2 < exp ((p : ℝ) + 1) := by
    have htwo : (2 : ℝ) < exp 1 := by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hpow := pow_lt_pow_left₀ htwo (by norm_num) (Nat.succ_ne_zero p)
    rw [← exp_nat_mul, mul_one, Nat.cast_succ] at hpow
    apply lt_of_le_of_lt _ hpow
    rw [pow_succ]
    exact_mod_cast Nat.mul_le_mul_right 2 hc
  rw [← mul_assoc]
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hcount (exp_pos _)) ?_
  rw [← exp_add, exp_le_exp]
  refine (add_le_add_left hsize _).trans_eq ?_
  dsimp [t]
  field_simp
  ring

/-- One empirical distribution of size `m` approximates every test in a family
of at most `2^p` bounded tests, with arbitrary nonnegative real sampling weights. -/
theorem simultaneous_sampling [Nonempty X] {p u m : ℕ}
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hs : ∑ x, w x = 1)
    (v : H → X → ℝ) (hv : ∀ h x, |v h x| ≤ 1)
    (hc : Fintype.card H ≤ 2 ^ p) (hu : 0 < u) (hm : 16 * (p + 1) * u ^ 2 ≤ m) :
    ∃ draw : Fin m → X, ∀ h, |(∑ j, v h (draw j)) / m - ∑ x, w x * v h x| ≤ 1 / (u : ℝ) := by
  let t := 1 / (8 * (u : ℝ))
  let W (d : Fin m → X) := ∏ i, w (d i)
  let S (d : Fin m → X) (h : H) := ∑ i, (v h (d i) - ∑ x, w x * v h x)
  let F (d : Fin m → X) (h : H) := exp (t * S d h) + exp (-t * S d h)
  have hu' : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have ht : 0 < t := by unfold t; positivity
  have ht' : |t| ≤ 1 / 2 := by
    rw [abs_of_pos ht]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hW : ∀ d, 0 ≤ W d := fun d => prod_nonneg fun i _ => hw (d i)
  have hsum : ∑ d, W d = 1 := by rw [show (∑ d, W d) = _ from product_sum m w, hs, one_pow]
  have hF (h : H) : ∑ d, W d * F d h ≤ 2 * exp (m * (4 * t ^ 2)) := by
    simp only [F, mul_add, sum_add_distrib, two_mul]
    have hneg := sample_mgf m w hw hs (v h) (hv h) (-t) (by rwa [abs_neg])
    rw [neg_sq] at hneg
    exact add_le_add (sample_mgf m w hw hs (v h) (hv h) t ht') hneg
  have htotal : ∑ d, W d * (∑ h, F d h) < ∑ d, W d * exp (t * (m * (1 / (u : ℝ)))) := by
    rw [← sum_mul, hsum, one_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine lt_of_le_of_lt (sum_le_sum fun h _ => hF h) ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
    exact sampling_budget hc hu hm
  obtain ⟨d, _, hd⟩ := exists_lt_of_sum_lt htotal
  have hd' := lt_of_mul_lt_mul_left hd (hW d)
  refine ⟨d, fun h => ?_⟩
  have hsingle : exp (t * |S d h|) ≤ ∑ k, F d k := by
    refine le_trans ?_ (single_le_sum (f := F d)
      (fun k _ => add_nonneg (exp_pos _).le (exp_pos _).le) (mem_univ h))
    unfold F
    rcases le_total 0 (S d h) with hpos | hneg
    · rw [abs_of_nonneg hpos]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hneg, mul_neg, ← neg_mul]
      exact le_add_of_nonneg_left (exp_pos _).le
  have hbound := le_of_mul_le_mul_left (exp_le_exp.mp (hsingle.trans hd'.le)) ht
  have hm' : 0 < (m : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by positivity : 0 < 16 * (p + 1) * u ^ 2) hm
  have hS : S d h = (m : ℝ) * ((∑ j, v h (d j)) / m - ∑ x, w x * v h x) := by
    simp only [S, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_sub, mul_div_cancel₀ _ hm'.ne']
  rw [hS, abs_mul, abs_of_pos hm'] at hbound
  exact le_of_mul_le_mul_left hbound hm'

end
end Noise
