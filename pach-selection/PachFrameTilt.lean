module

public import PachScaling
public import PachTilt

/-! Product marginals and feasible one-color tilts in Theorem 2′, §4.1. -/

@[expose] public section

namespace PachSelection

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {κ : ι → Type*} {q : ∀ i, κ i → ℝ}

private theorem frameProduct_update (q : ∀ i, κ i → ℝ) (i : ι) (f : κ i → ℝ)
    (J : ∀ i, κ i) :
    (∏ k, Function.update q i (fun l => q i l * f l) k (J k)) =
      (∏ k, q k (J k)) * f (J i) := by
  calc
    _ = ∏ k, q k (J k) * (if k = i then f (J i) else 1) := by
      refine prod_congr rfl fun k _ => ?_
      by_cases h : k = i
      · subst k
        simp
      · simp [h]
    _ = _ := by rw [prod_mul_distrib]; simp

variable [∀ i, Fintype (κ i)]

/-- The independent transversal law has total mass one. -/
theorem sum_frameProduct (hs : ∀ i, ∑ j, q i j = 1) :
    (∑ J : ∀ i, κ i, ∏ i, q i (J i)) = 1 := by
  rw [← Fintype.prod_sum q]
  exact prod_eq_one fun i _ => hs i

variable [∀ i, DecidableEq (κ i)]

/-- The marginal of a color is its given law, even when some masses vanish. -/
theorem sum_frameProduct_fiber (hs : ∀ i, ∑ j, q i j = 1) (i : ι) (j : κ i) :
    (∑ J ∈ univ.filter (fun J : ∀ i, κ i => J i = j), ∏ k, q k (J k)) = q i j := by
  let f := fun l : κ i => if l = j then (1 : ℝ) else 0
  let r := Function.update q i (fun l => q i l * f l)
  rw [sum_filter]
  calc
    _ = ∑ J : ∀ i, κ i, ∏ k, r k (J k) := by
      refine sum_congr rfl fun J _ => ?_
      dsimp only [r]
      rw [frameProduct_update q i f J]
      simp [f]
    _ = _ := by
      rw [← Fintype.prod_sum r, prod_eq_single i]
      · simp [r, f, mul_ite]
      · intro k _ hk
        rw [show r k = q k from Function.update_of_ne hk _ _, hs k]
      · simp

/-- Tilting one index and normalizing its color realizes `eventTilt` on the
determinant weights at the same frame, including on the simplex boundary. -/
theorem exists_frameWeight_tilt (X : ∀ i, κ i → ι → ℝ)
    (hq : ∀ i, (∀ j, 0 ≤ q i j) ∧ ∑ j, q i j = 1) (i : ι) (j : κ i) (t : ℝ) :
    ∃ q' : ∀ i, κ i → ℝ, (∀ k, (∀ l, 0 ≤ q' k l) ∧ ∑ l, q' k l = 1) ∧
      frameWeight q' X = eventTilt (frameWeight q X)
        (univ.filter fun J : ∀ i, κ i => J i = j) (q i j) t := by
  let d := 1 + q i j * (Real.exp t - 1)
  let f := fun l : κ i => Real.exp (t * (if l = j then 1 else 0)) / d
  have hd : 0 < d := by
    by_cases h : q i j = 0
    · simp [d, h]
    have h1 : q i j ≤ 1 :=
      (single_le_sum (fun l _ => (hq i).1 l) (mem_univ j)).trans_eq (hq i).2
    dsimp only [d]
    linarith only [h1, mul_pos (((hq i).1 j).lt_of_ne (Ne.symm h)) (Real.exp_pos t)]
  have hs : (∑ l, q i l * Real.exp (t * (if l = j then 1 else 0))) = d := by
    calc
      _ = ∑ l, (q i l + if l = j then q i l * (Real.exp t - 1) else 0) := by
        refine sum_congr rfl fun l _ => ?_
        by_cases h : l = j
        · simp [h, mul_sub]
        · simp [h]
      _ = _ := by rw [sum_add_distrib, (hq i).2, Fintype.sum_ite_eq']
  refine ⟨Function.update q i (fun l => q i l * f l), ?_, ?_⟩
  · intro k
    by_cases h : k = i
    · subst k
      rw [Function.update_self]
      refine ⟨fun l => mul_nonneg ((hq i).1 l) (div_nonneg (Real.exp_pos _).le hd.le), ?_⟩
      simp only [f, ← mul_div_assoc, ← sum_div, hs, div_self hd.ne']
    · rw [Function.update_of_ne h]
      exact hq k
  · funext J
    simp only [frameWeight, frameProduct_update, eventTilt, mem_filter, mem_univ, true_and, f, d]
    ring

end PachSelection

end
