module

public import FormulaComposition.Covariance
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth

open Finset Real
open scoped Classical

abbrev Fair (X : Type) [Fintype X] := {r : X → Bool // bias r = 0}

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

theorem fair_card (he : Even (Fintype.card X)) :
    Fintype.card (X → Bool) ≤ Fintype.card X * Fintype.card (Fair X) := by
  obtain ⟨n, hn⟩ := he
  rw [← two_mul] at hn
  let A := powersetCard n (univ : Finset X)
  have hc : A.card = Nat.centralBinom n := by
    rw [show A = _ from rfl, card_powersetCard, card_univ, hn]; rfl
  let f (s : A) (x : X) := decide (x ∈ s.val)
  have hb (s : A) : bias (f s) = 0 := by
    have hs : s.val.card = n := (mem_powersetCard.mp s.property).2
    have hm : mass (f s) true = 1 / 2 := by
      have hp : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
      unfold mass expUnif
      simp only [f, decide_eq_true_eq, sum_boole, filter_mem_eq_inter, univ_inter, hs]
      rw [div_eq_iff hp.ne', hn]; push_cast; ring
    rw [mass_identity] at hm
    norm_num [boolSign] at hm
    linarith
  let g : A → Fair X := fun s => ⟨f s, hb s⟩
  have hi : Function.Injective g := by
    intro s t h
    have hh : f s = f t := congrArg Subtype.val h
    apply Subtype.ext
    ext x
    simpa [f] using congrFun hh x
  have hle := Fintype.card_le_of_injective g hi
  rw [Fintype.card_coe, hc] at hle
  rw [Fintype.card_fun, Fintype.card_bool, hn, pow_mul, show 2 ^ 2 = 4 by decide]
  have hn' : 0 < n := by have := Fintype.card_pos (α := X); omega
  exact (Nat.four_pow_le_two_mul_self_mul_centralBinom n hn').trans (Nat.mul_le_mul_left _ hle)

theorem fair_nonempty (he : Even (Fintype.card X)) : Nonempty (Fair X) := by
  have h := Fintype.card_pos (α := X → Bool) |>.trans_le (fair_card he)
  exact Fintype.card_pos_iff.mp (Nat.pos_of_mul_pos_left h)

private theorem fair_mean (he : Even (Fintype.card X)) (f : (X → Bool) → ℝ) (hf : ∀ s, 0 ≤ f s) :
    expUnif (fun s : Fair X => f s) ≤ Fintype.card X * expUnif f := by
  let _ : Nonempty (Fair X) := fair_nonempty he
  let e : Fair X ↪ (X → Bool) := ⟨Subtype.val, Subtype.val_injective⟩
  have hs : ∑ s : Fair X, f s ≤ ∑ s, f s := by
    change ∑ s : Fair X, f (e s) ≤ ∑ s, f s
    rw [← sum_map (e := e) (f := f)]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hf i
  have hc : (Fintype.card (X → Bool) : ℝ) ≤ Fintype.card X * (Fintype.card (Fair X) : ℝ) := by
    exact_mod_cast fair_card he
  rw [expUnif, expUnif, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg _)).trans
    ((mul_le_mul_of_nonneg_left hc (sum_nonneg fun i _ => hf i)).trans_eq (by ring))

theorem fair_rowBound (he : Even (Fintype.card X)) {a : ℝ} (ha : 0 < a)
    (hn : 2 ≤ a ^ 4 * Fintype.card X) : RowBound (fun r : Fair X => r.val) a := by
  intro r
  refine (fair_mean he (fun s => exp (a * Fintype.card X * |cov r s|))
    (fun _ => (exp_pos _).le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (cov_laplace r a) (Nat.cast_nonneg _)).trans ?_
  rw [← mul_assoc, show 4 * a ^ 2 * (Fintype.card X : ℝ) =
    2 * a ^ 2 * Fintype.card X + 2 * a ^ 2 * Fintype.card X by ring, exp_add]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [show 2 * a ^ 2 * (Fintype.card X : ℝ) = 2 * (a ^ 2 * Fintype.card X) by ring,
    two_mul, exp_add, ← sq]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity : 0 ≤ a ^ 2 * Fintype.card X)
    (by linarith [add_one_le_exp (a ^ 2 * Fintype.card X)]) 2)
  nlinarith only [mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]

end FormulaComposition.Smooth
