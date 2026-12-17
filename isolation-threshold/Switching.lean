import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/- Binary cuts, independent source sampling and the switching hybrid. -/
namespace Half
open Finset
noncomputable section

variable {A B I P Ω : Type} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
  [Fintype P] [Fintype Ω]

def cut (x y : Bool) : ℝ := if x = y then 0 else 1

/-- Ordered pairs, diagonal included. A cut can separate at most half. -/
theorem cut_bound (f : A → Bool) :
    ∑ a, ∑ b, cut (f a) (f b) ≤ (Fintype.card A : ℝ) ^ 2 / 2 := by
  let c (a : A) : ℝ := if f a then 1 else -1
  have he (a b : A) : cut (f a) (f b) = (1 - c a * c b) / 2 := by
    unfold c cut
    cases f a <;> cases f b <;> norm_num
  simp only [he, div_eq_mul_inv, sum_sub_distrib, ← mul_sum, ← sum_mul, sum_const,
    card_univ, nsmul_eq_mul, mul_one]
  nlinarith [sq_nonneg (∑ a, c a)]

structure Law (A : Type) [Fintype A] where
  wt : A → ℝ
  nn : ∀ x, 0 ≤ wt x
  total : ∑ x, wt x = 1

def Law.av (μ : Law A) (f : A → ℝ) := ∑ a, μ.wt a * f a

theorem Law.const (μ : Law A) (c : ℝ) : μ.av (fun _ => c) = c := by
  simp only [av, ← sum_mul, μ.total, one_mul]

theorem Law.mono (μ : Law A) {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : μ.av f ≤ μ.av g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (μ.nn a)

theorem Law.sub (μ : Law A) (f g : A → ℝ) :
    μ.av (fun a => f a - g a) = μ.av f - μ.av g := by
  simp only [av, mul_sub, sum_sub_distrib]

theorem Law.sum_av (μ : Law A) (f : B → A → ℝ) :
    ∑ b, μ.av (f b) = μ.av (fun a => ∑ b, f b a) := by
  simp only [av, mul_sum]
  exact sum_comm

theorem Law.comm (μ : Law A) (ν : Law B) (f : A → B → ℝ) :
    μ.av (fun a => ν.av (f a)) = ν.av (fun b => μ.av (fun a => f a b)) := by
  simp only [av, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

def copies (I : Type) [Fintype I] [DecidableEq I] (μ : Law P) : Law (I → P) where
  wt q := ∏ j, μ.wt (q j)
  nn q := by
    suffices ∀ s : Finset I, 0 ≤ ∏ j ∈ s, μ.wt (q j) from this univ
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih => rw [prod_insert ha]; exact mul_nonneg (μ.nn _) ih
  total := by
    rw [← Fintype.prod_sum (κ := fun _ : I => P) (fun _ p => μ.wt p)]
    simp [μ.total]

private def exchange (i : I) : ((I → P) × P) ≃ ((I → P) × P) :=
  let swap := fun z : (I → P) × P => (Function.update z.1 i z.2, z.1 i)
  have h : Function.Involutive swap := by
    rintro ⟨q,p⟩
    simp [swap, Function.update_idem, Function.update_eq_self]
  ⟨swap, swap, h, h⟩

/-- Replacing a coordinate by a fresh draw leaves the product law invariant. -/
theorem resample (μ : Law P) (i : I) (f : (I → P) → ℝ) :
    (copies I μ).av (fun q => μ.av (fun p => f (Function.update q i p))) =
      (copies I μ).av f := by
  let ν := copies I μ
  have e : ∑ z : (I → P) × P, ν.wt z.1 * (μ.wt z.2 * f (Function.update z.1 i z.2)) =
      ∑ z : (I → P) × P, ν.wt z.1 * (μ.wt z.2 * f z.1) := by
    apply Fintype.sum_equiv (exchange i)
    rintro ⟨q,p⟩
    change ν.wt q * (μ.wt p * f (Function.update q i p)) =
      ν.wt (Function.update q i p) * (μ.wt (q i) * f (Function.update q i p))
    have factor (u : I → P) : ν.wt u = μ.wt (u i) * ∏ j ∈ univ.erase i, μ.wt (u j) :=
      (mul_prod_erase _ (fun j => μ.wt (u j)) (mem_univ i)).symm
    rw [factor, factor (Function.update q i p), Function.update_self]
    have hh : (∏ j ∈ univ.erase i, μ.wt (Function.update q i p j)) =
        ∏ j ∈ univ.erase i, μ.wt (q j) := by
      exact prod_congr rfl fun j hj => by simp [(mem_erase.mp hj).1]
    rw [hh]; ring
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at e
  simp only [← mul_sum, ← sum_mul, μ.total, one_mul] at e
  exact e

/-- The minimum advantage of a single frozen-slot test is controlled by
    the difference between endpoint separation and the complete-graph cut bound.
    Here μ is any coupling of a YES and a NO source; ρ is the shared coin law. -/
theorem switching (μ : Law P) (ρ : Law Ω) (S : A → A → Finset I)
    (color : Finset I → (I → P) → Ω → A → Bool) (p γ : ℝ) (hγ : 0 ≤ γ)
    (hp : ∀ a b, a ≠ b → ∀ q, p ≤ ρ.av (fun r =>
      cut (color (S a b) q r a) (color (S a b) q r b)))
    (hgap : (Fintype.card A : ℝ) ^ 2 / 2 +
      (Fintype.card A : ℝ) ^ 2 * (Fintype.card I : ℝ) * γ <
      (Fintype.card A : ℝ) * ((Fintype.card A : ℝ) - 1) * p) :
    ∃ a b s i q r, i ∈ S a b ∧ i ∉ s ∧ s ⊆ S a b ∧ γ ≤ μ.av (fun x =>
      let u := Function.update q i x
      cut (color (insert i s) u r a) (color (insert i s) u r b) -
      cut (color s u r a) (color s u r b)) := by
  classical
  let ν := copies I μ
  let sep := fun (a b : A) (s : Finset I) (q : I → P) (r : Ω) =>
    cut (color s q r a) (color s q r b)
  let F := fun a b s => ν.av (fun q => ρ.av (sep a b s q))
  by_contra no
  have step (a b : A) (s : Finset I) (i : I) (hi : i ∈ S a b)
      (hn : i ∉ s) (hs : s ⊆ S a b) : F a b (insert i s) - F a b s ≤ γ := by
    let diff := fun q r => sep a b (insert i s) q r - sep a b s q r
    have one (q : I → P) (r : Ω) : μ.av (fun x => diff (Function.update q i x) r) ≤ γ := by
      apply le_of_not_ge
      intro h
      exact no ⟨a,b,s,i,q,r,hi,hn,hs,h⟩
    change ν.av (fun q => ρ.av (sep a b (insert i s) q)) -
      ν.av (fun q => ρ.av (sep a b s q)) ≤ γ
    rw [← Law.sub]
    simp_rw [← Law.sub]
    rw [← resample μ i (fun q => ρ.av (diff q))]
    refine le_trans (Law.mono _ (g := fun _ => γ) ?_) (Law.const _ _).le
    intro q
    rw [Law.comm μ ρ (fun x => diff (Function.update q i x))]
    exact (ρ.mono (one q)).trans (ρ.const γ).le
  have chain (a b : A) (s : Finset I) (hs : s ⊆ S a b) :
      F a b s ≤ F a b ∅ + (s.card : ℝ) * γ := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨h1,h2⟩ := insert_subset_iff.mp hs
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith [step a b s i h1 hi h2, ih h2]
  let m : ℝ := Fintype.card A
  let u : ℝ := (Fintype.card I : ℝ) * γ
  have base : ∑ a, ∑ b, F a b ∅ ≤ m ^ 2 / 2 := by
    unfold F
    simp_rw [Law.sum_av]
    refine le_trans (ν.mono (g := fun _ => m ^ 2 / 2) ?_) (ν.const _).le
    intro q
    exact (ρ.mono (fun r => cut_bound (color ∅ q r))).trans (ρ.const _).le
  have each (a b : A) : (p - (if a = b then p else 0)) ≤ F a b ∅ + u := by
    have cap := (chain a b (S a b) (Subset.refl _)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_univ (S a b)) : ((S a b).card : ℝ) ≤ Fintype.card I) hγ)
        (F a b ∅))
    apply le_trans _ cap
    by_cases hab : a = b
    · subst b
      simp [F, sep, cut, Law.const]
    · rw [ite_eq_right hab, sub_zero]
      exact (ν.const p).symm.le.trans (ν.mono (hp a b hab))
  have all := sum_le_sum (s := univ) fun a _ => sum_le_sum (s := univ) fun b _ => each a b
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    sum_ite_eq, mem_univ, ite_true] at all
  unfold m u at *
  linarith

end
end Half
