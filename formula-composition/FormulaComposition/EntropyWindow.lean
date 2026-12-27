module

public import FormulaComposition.EntropyMiddle
public import FormulaComposition.EntropyGrid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Entropy
open Finset Real Filter FormulaComposition.Count Blocks
open scoped Classical
noncomputable section

variable {u : ℕ}

def order3 (i : Fin 3) : Equiv.Perm (Fin 3) := Equiv.swap 2 i

def window (i : Fin 3) (x y : Bits u) : Input 3 u := fun j =>
  if j = order3 i 0 then x else if j = order3 i 1 then y else fun _ => false

theorem window_xor (R : Source u) (i : Fin 3) (x y : Bits u) :
    xorValue R (window i x y) = xor (parityRow (R i (fun _ => false)) (R (order3 i 0)) x)
      (R (order3 i 1) y) := by
  have hinj : Function.Injective boolSign := by
    intro a b he; cases a <;> cases b <;> first | rfl | norm_num [boolSign] at he
  apply hinj
  unfold parityRow
  rw [sign_xorValue,sign_xor,sign_xor]
  unfold xorSign
  rw [← Equiv.prod_comp (order3 i),Fin.prod_univ_succ,Fin.prod_univ_succ,Fin.prod_univ_one]
  have hi : order3 i 2 = i := by simp [order3]
  change boolSign (R (order3 i 0) (window i x y (order3 i 0))) *
    (boolSign (R (order3 i 1) (window i x y (order3 i 1))) *
    boolSign (R (order3 i 2) (window i x y (order3 i 2)))) = _
  have h0 : window i x y (order3 i 0) = x := by simp [window]
  have h1 : window i x y (order3 i 1) = y := by simp [window]
  have h2 : window i x y (order3 i 2) = fun _ => false := by simp [window]
  rw [h0,h1,h2,hi]; ring

theorem window_inj (s : Finset (Source u)) (i : Fin 3) (z : Row (Bits u)) (b : Bool) :
    Knows (fiber s (key i) z)
      (join (fun R => parityRow b (R (order3 i 0))) (fun R => R (order3 i 1))) id := by
  intro R hR S hS he
  obtain ⟨h0,h1⟩ := Prod.mk.inj he
  have h2 : R i = S i := (mem_fiber.mp hR).2.trans (mem_fiber.mp hS).2.symm
  change R = S
  funext j
  obtain ⟨j,rfl⟩ := (order3 i).surjective j
  fin_cases j
  · exact parityRow_inj b h0
  · exact h1
  change R (order3 i 2) = S (order3 i 2)
  simpa [order3] using h2

theorem room_small {Ω β : Type} (i : Fin 3) (z : Row (Bits u)) (s : Finset Ω) (P : Ω → Piece 3 u)
    (F : Piece 3 u → β) (h : ((room i z).card : ℝ) ≤ exp ((1+1/10^10)*info u))
    (hm : ∀ t ∈ s, P t ∈ (room i z).image Prod.fst) (q : Finset Ω) (hq : q ⊆ s) :
    H q (fun t => F (P t)) ≤ (log 2 + 3/10^10)*volume q (Bits u) := by
  rcases q.eq_empty_or_nonempty with rfl | ⟨t,ht⟩
  · simp [H,volume]
  have hp : 0 < (((room i z).image Prod.fst).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨P t,hm _ (hq ht)⟩)
  have he := (log_le_iff_le_exp hp).mpr ((Nat.cast_le.mpr card_image_le).trans h)
  have hk : Knows q P (fun t => F (P t)) := fun _ _ _ _ e => congrArg F e
  have hh := hk.le.trans ((H_range q P _ (fun t ht => hm t (hq ht))).trans
    (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)))
  rw [mul_left_comm,bits_volume] at hh
  linarith [mul_le_mul_of_nonneg_right log_two_lt_d9.le (volume_nn q (Bits u)),volume_nn q (Bits u)]

end
end FormulaComposition.Entropy

#print axioms FormulaComposition.Entropy.window_xor
