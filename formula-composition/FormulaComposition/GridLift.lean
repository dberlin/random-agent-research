module

public import FormulaComposition.Stencil
public import FormulaComposition.SliceMoments
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition.Smooth.Grid

open Finset Polynomial

variable {k m r t : ℕ}

noncomputable def lift (t : ℕ) (g : Bits k → ℝ) (x : ℝ) := average ⌊(t : ℝ) + x⌋₊ g

private theorem node_integral (ht : 2 * r * m ≤ t) (hk : t + 2 * r * m ≤ k)
    (i : ℕ) (hi : i ∈ range (2 * m + 1)) :
    ∃ w : ℕ, w ≤ k ∧ (w : ℝ) = t + node m r i := by
  have h : 2 * r * i ≤ 2 * r * (2 * m) := Nat.mul_le_mul_left _ (by simp at hi; omega)
  refine ⟨t + 2 * r * i - 2 * r * m, Nat.sub_le_iff_le_add.mpr (by nlinarith), ?_⟩
  rw [Nat.cast_sub (by omega : 2 * r * m ≤ t + 2 * r * i), node]; push_cast; ring

private theorem grid_congr (ht : 2 * r * m ≤ t) (hk : t + 2 * r * m ≤ k)
    (ht1 : 1 ≤ t) (hr : t + r ≤ k) {f g : ℝ → ℝ}
    (h : ∀ w : ℕ, w ≤ k → f ((w : ℝ) - t) = g ((w : ℝ) - t)) :
    functional m r f = functional m r g := by
  have h₁ : f (-1) = g (-1) := by
    have hh := h (t - 1) (by omega)
    rwa [Nat.cast_sub ht1, Nat.cast_one, sub_right_comm, sub_self, zero_sub] at hh
  have h₂ : f r = g r := by simpa using h (t + r) hr
  have h₃ (i : ℕ) (hi : i ∈ range (2 * m + 1)) : f (node m r i) = g (node m r i) := by
    obtain ⟨w, hw, he⟩ := node_integral ht hk i hi
    simpa only [he, add_sub_cancel_left] using h w hw
  unfold functional
  apply sum_congr rfl
  intro i hi
  have h₄ : f (-node m r i) = g (-node m r i) := by
    have hi' : i ≤ 2 * m := by simp at hi; omega
    have hn : -node m r i = node m r (2 * m - i) := by
      unfold node; rw [Nat.cast_sub hi']; push_cast; ring
    rw [hn, h₃ _ (mem_range.mpr (by omega))]
  simp only [stencil, difference, h₁, h₂, h₃ i hi, h₄]

theorem functional_sum {ι : Type} (S : Finset ι) (c : ι → ℝ) (f : ι → ℝ → ℝ) :
    functional m r (fun x => ∑ i ∈ S, c i * f i x) = ∑ i ∈ S, c i * functional m r (f i) := by
  unfold functional
  simp_rw [mul_sum]
  rw [sum_comm (s := S)]
  apply sum_congr rfl
  intro i _
  simp only [stencil, difference, ← sum_sub_distrib, sum_div, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

private theorem mon_annihilation (ht : 2 * r * m ≤ t) (hk : t + 2 * r * m ≤ k)
    (ht1 : 1 ≤ t) (hr : t + r ≤ k) (hr1 : 1 ≤ r)
    (T : Finset (Fin k)) (hT : T.card < 2 * m) : functional m r (lift t (mon T)) = 0 := by
  obtain ⟨P, hP, he⟩ := mon_polynomial T
  let Q := P.comp (C (t : ℝ) + X)
  have hq : Q.natDegree < 2 * m := by
    have hh : (C (t : ℝ) + X).natDegree ≤ 1 := natDegree_add_le _ _ |>.trans (by simp)
    exact natDegree_comp_le.trans_lt ((Nat.mul_le_mul_left _ hh).trans_lt (by simpa using hP.trans_lt hT))
  refine Eq.trans (grid_congr ht hk ht1 hr ?_) (functional_zero hr1 Q hq)
  intro w hw
  simp [lift, Q, eval_comp, he w hw]

theorem character_annihilation (ht : 2 * r * m ≤ t) (hk : t + 2 * r * m ≤ k)
    (ht1 : 1 ≤ t) (hr : t + r ≤ k) (hr1 : 1 ≤ r)
    (T : Finset (Fin k)) (hT : T.card < 2 * m) : functional m r (lift t (character T)) = 0 := by
  have he (x : ℝ) : lift t (character T) x =
      ∑ S ∈ T.powerset, (-2 : ℝ) ^ S.card * lift t (mon S) x := character_average T _
  rw [funext he, functional_sum T.powerset (fun S => (-2 : ℝ) ^ S.card) (fun S => lift t (mon S))]
  refine sum_eq_zero fun S hS => ?_
  rw [mon_annihilation ht hk ht1 hr hr1 S ((card_le_card (mem_powerset.mp hS)).trans_lt hT), mul_zero]

end FormulaComposition.Smooth.Grid
