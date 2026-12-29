module

public import Confidence

@[expose] public section
noncomputable section
namespace Confidence
open Finset JumpCharge TransportPin
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Constants and both signs of any retained input of the gate. -/
def SimpleOn (A H : Finset I) (g : Cube I → Bool) : Prop :=
  (∃ b, g = fun _ => b) ∨
    ∃ i ∈ A ∩ H, g = (fun z => z i) ∨ g = (fun z => !z i)

/-- Uniform error on the live cube, including ties according to `zero`. -/
def loss (P : Cube I → ℝ) (zero : Bool) (H : Finset I) (x : Cube I) (g : Cube I → Bool) :=
  𝔼 z, if Move.threshold zero (P (overwrite x H z)) = g z then (0 : ℝ) else 1

def CloseToSimple (P : Cube I → ℝ) (zero : Bool) (s : ℝ) (A H : Finset I) (x : Cube I) : Prop :=
  ∃ g, SimpleOn A H g ∧ loss P zero H x g ≤ Real.exp (-2*s)

/-- Fix one coordinate before running the independent restriction. -/
def pinBit (P : Cube I → ℝ) (i : I) (b : Bool) (z : Cube I) :=
  P (overwrite (fun _ => b) (univ.erase i) z)

omit [Fintype I] in
private theorem simple_bit {A H : Finset I} {i : I} (hi : i ∈ A) (c : Bool → Bool) :
    SimpleOn A (insert i H) (fun z => c (z i)) := by
  by_cases h : c false = c true
  · left
    exact ⟨c true, funext fun z => by cases z i <;> simp [h]⟩
  right
  refine ⟨i, mem_inter.mpr ⟨hi, mem_insert_self ..⟩, ?_⟩
  cases hf : c false <;> cases ht : c true
  · exact (h (hf.trans ht.symm)).elim
  · left; funext z; cases z i <;> simp [hf,ht]
  · right; funext z; cases z i <;> simp [hf,ht]
  · exact (h (hf.trans ht.symm)).elim

/-- A retained coordinate is exactly fair on its fiber. The two slice errors
    average even if the auxiliary independent mask already contains `i`. -/
theorem slice_loss (P : Cube I → ℝ) (zero : Bool) (i : I) (H : Finset I) (x : Cube I) :
    let c := fun b => Move.threshold zero (conditional (pinBit P i b) H x ∅)
    2 * loss P zero (insert i H) x (fun z => c (z i)) =
      error (pinBit P i false) zero H x + error (pinBit P i true) zero H x := by
  have ev (z : Cube I) : P (overwrite x (insert i H) z) = pinBit P i (z i) (overwrite x H z) := by
    unfold pinBit
    apply congrArg P
    funext j
    by_cases h : j = i <;> simp [overwrite,h]
  have inv (b : Bool) (z : Cube I) : pinBit P i b (overwrite x H (toggle i z)) =
      pinBit P i b (overwrite x H z) := by
    unfold pinBit
    apply congrArg P
    funext j
    by_cases h : j = i <;> simp [overwrite,toggle,h]
  dsimp only [loss,error]
  rw [two_mul]
  conv_lhs => rhs; rw [← expect_toggle i]
  rw [← expect_add_distrib, ← expect_add_distrib]
  apply expect_congr rfl
  intro z _
  have hb : z i = false ∨ z i = true := by cases z i <;> simp
  simp only [ev, inv, show toggle i z i = !z i by simp [toggle]]
  rcases hb with h|h <;> simp [h, add_comm]

/-- The two constant slice predictions glue to either a constant or one
    signed literal, at the very same confidence level. -/
theorem glue {P : Cube I → ℝ} {zero : Bool} {s : ℝ} {A H : Finset I} {i : I} {x : Cube I}
    (hi : i ∈ A) (hf : error (pinBit P i false) zero H x ≤ Real.exp (-2*s))
    (ht : error (pinBit P i true) zero H x ≤ Real.exp (-2*s)) :
    CloseToSimple P zero s A (insert i H) x := by
  let c := fun b => Move.threshold zero (conditional (pinBit P i b) H x ∅)
  refine ⟨fun z => c (z i), simple_bit hi c, ?_⟩
  have he := slice_loss P zero i H x
  change 2 * loss P zero (insert i H) x (fun z => c (z i)) = _ at he
  linarith only [he,hf,ht]

end Confidence
