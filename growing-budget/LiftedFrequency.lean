module
public import FourierReduction
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Rat.Floor

@[expose] public section
noncomputable section
namespace GrowingBudget.FreqModel
open Finset

abbrev Row (t h : ℕ) := Fin h × Bool × Fin t
abbrev Loc (t h : ℕ) := Row t h × Bool
abbrev Freq (Q : Finset ℕ) := (q : ↥Q) × {k : ℕ // 0 < k ∧ k < q.val}

variable {t h m : ℕ} {Q : Finset ℕ}

instance numFintype (q : ℕ) : Fintype {k : ℕ // 0 < k ∧ k < q} :=
  Fintype.ofFinset (Ioo 0 q) (fun _ => mem_Ioo)

def freq (x : Freq Q) : ℚ := x.2.val / (x.1.val : ℚ)

def delta (x : Loc t h → Freq Q) : ℚ := Int.fract (∑ i, freq (x i))

def rowSum (x : Loc t h → Freq Q) (r : Row t h) : ℚ :=
  freq (x (r,false)) + freq (x (r,true))

def colSum (x : Loc t h → Freq Q) (j : Fin h × Bool) : ℚ :=
  ∑ r : Bool × Fin t, freq (x ((j.1,r),j.2))

def digitCos (E : Finset (Fin m)) (x : ℚ) : ℝ :=
  ∏ j ∈ E, |Real.cos (Real.pi * 2^j.val * (x:ℝ))|

def weight (A B : Finset (Fin m)) (x : Loc t h → Freq Q) : ℝ :=
  (∏ r, digitCos A (rowSum x r)) * ∏ j, digitCos B (colSum x j)

theorem digitCos_nonneg (E : Finset (Fin m)) (v : ℚ) : 0 ≤ digitCos E v :=
  prod_nonneg fun _ _ => abs_nonneg _

theorem digitCos_le_one (E : Finset (Fin m)) (v : ℚ) : digitCos E v ≤ 1 :=
  prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)

theorem card_loc (t h : ℕ) : Fintype.card (Loc t h) = 4*t*h := by
  simp [Loc, Row]; ring

end GrowingBudget.FreqModel
