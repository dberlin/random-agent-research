module
public import LinearExtension
public import Mathlib.Tactic.FinCases

@[expose] public section
namespace PartialComposition.Secret.Majority
open Finset
open scoped Classical
noncomputable section

abbrev X := Cube (Fin 5)
private def opp (x : X) : X := fun i => !(x i)
private def topRow : X := fun _ => true
private def row (j : Fin 5) : X := fun i => decide ((i.val + j.val) % 5 < 3)
private def diff (p : X → ℝ) (x : X) := p x - p (opp x)
private def Balanced (p : X → ℝ) := ∑ j, diff p (row j) = diff p topRow
private def AffineSum (p : X → ℝ) := ∀ x, p x + p (opp x) = p topRow + p (opp topRow)

private theorem linear_product {p q : X → ℝ} (hp : AffineSum p) (hq : AffineSum q)
    (bp : Balanced p) (bq : Balanced q) : Balanced (fun x => p x * q x) := by
  have h (x : X) : 2 * diff (fun z => p z * q z) x =
      (p topRow + p (opp topRow)) * diff q x + (q topRow + q (opp topRow)) * diff p x := by
    rw [← hp x, ← hq x]; unfold diff; ring
  unfold Balanced at *
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [mul_sum]; simp_rw [h]; rw [sum_add_distrib, ← mul_sum, ← mul_sum, bp, bq]

/-- The odd part of any quadratic is linear. Each column of the five
    cyclic test rows has signed sum one. -/
private theorem test {p : X → ℝ} {d : ℕ} (h : Deg (ordinary (Fin 5)).coord d p) :
    (d = 0 → ∀ x y, p x = p y) ∧ (d ≤ 1 → AffineSum p) ∧ (d ≤ 2 → Balanced p) := by
  induction h with
  | const a => exact ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ => by simp [Balanced, diff]⟩
  | var i =>
    refine ⟨by simp, fun _ x => ?_, fun _ => ?_⟩
    · change sgn (x i) + sgn (!(x i)) = sgn true + sgn false
      cases x i <;> norm_num [sgn]
    · fin_cases i <;> norm_num [Balanced, diff, Fin.sum_univ_succ, Bits.coord, ordinary,
        bit, sgn, row, opp, topRow, Fin.val_succ]
  | @add d p q _ _ a b =>
    refine ⟨fun e x y => congrArg₂ (· + ·) (a.1 e x y) (b.1 e x y), fun e x => ?_, fun e => ?_⟩
    · linarith [a.2.1 e x, b.2.1 e x]
    · have h (x) : diff (fun z => p z + q z) x = diff p x + diff q x := by unfold diff; ring
      have ap := a.2.2 e
      have bq := b.2.2 e
      unfold Balanced at ap bq ⊢; simp_rw [h]; rw [sum_add_distrib, ap, bq]
  | @mul m n p q _ _ a b =>
    refine ⟨fun e x y => congrArg₂ (· * ·) (a.1 (by omega) x y) (b.1 (by omega) x y),
      fun e x => ?_, fun e => ?_⟩
    · rcases show m = 0 ∨ n = 0 by omega with u | u
      · simp only [a.1 u x topRow, a.1 u (opp x) topRow, a.1 u (opp topRow) topRow,
          ← mul_add, b.2.1 (by omega) x]
      · simp only [b.1 u x topRow, b.1 u (opp x) topRow, b.1 u (opp topRow) topRow,
          ← add_mul, a.2.1 (by omega) x]
    · by_cases u : m = 0
      · have h (x) : diff (fun z => p z * q z) x = p topRow * diff q x := by
          simp only [diff, a.1 u x topRow, a.1 u (opp x) topRow, mul_sub]
        have bq := b.2.2 (by omega)
        unfold Balanced at bq ⊢; simp_rw [h]; rw [← mul_sum, bq]
      by_cases v : n = 0
      · have h (x) : diff (fun z => p z * q z) x = diff p x * q topRow := by
          simp only [diff, b.1 v x topRow, b.1 v (opp x) topRow, sub_mul]
        have ap := a.2.2 (by omega)
        unfold Balanced at ap ⊢; simp_rw [h]; rw [← sum_mul, ap]
      exact linear_product (a.2.1 (by omega)) (b.2.1 (by omega)) (a.2.2 (by omega)) (b.2.2 (by omega))
  | mono _ e a => exact ⟨fun _ => a.1 (by omega), fun _ => a.2.1 (by omega), fun _ => a.2.2 (by omega)⟩

def count (x : X) := #{i | x i = true}
def majority (x : X) := decide (3 ≤ count x)
def f : Promise X := fun x => some (majority x)
def line (x : X) : ℝ := 1/2 + (∑ i, bit i x)/6

theorem ordinary_one : Deg (ordinary (Fin 5)).coord 1 line ∧
    ∀ x, |line x - (if majority x = true then 1 else 0)| ≤ 1/3 := by
  constructor
  · exact (Deg.constant _).add ((Deg.sum univ bit (fun i _ => Deg.var i)).div 6)
  intro x
  have h (i : Fin 5) : bit i x = 2 * (if x i = true then (1:ℝ) else 0) - 1 := by
    unfold bit; cases x i <;> norm_num [sgn]
  have e : line x = 1/2 + (2 * (count x : ℝ) - 5)/6 := by
    unfold line count; simp_rw [h]; rw [sum_sub_distrib, ← mul_sum]; simp
  have l : count x ≤ 5 := (card_filter_le _ _).trans (by simp)
  rw [e]; simp only [majority, decide_eq_true_eq, abs_le]
  have high : (count x : ℝ) ≤ 5 := by exact_mod_cast l
  split
  · rename_i u
    have low : (3:ℝ) ≤ count x := by exact_mod_cast u
    constructor <;> linarith
  · rename_i u
    have low : (count x : ℝ) ≤ 2 := by exact_mod_cast (show count x ≤ 2 by omega)
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (count x)]

private theorem compare_degree {d : ℕ} {p : X → ℝ} (hp : Deg (ordinary (Fin 5)).coord d p)
    (err : ∀ x, |p x - (if majority x = true then 1 else 0)| ≤ 1/3) : bdeg f ≤ 3*d := by
  apply extension_transfer (f:=f) true (fun x => majority x = true)
    (fun x s h => by simp only [f, Option.some.injEq] at h; rw [h]) hp
  intro x
  have hx := err x
  by_cases h : majority x = true <;> simpa only [h, ite_true, ite_false] using hx

theorem bounded_three : bdeg f = 3 := by
  apply le_antisymm (compare_degree ordinary_one.1 ordinary_one.2)
  by_contra! small
  obtain ⟨p,h,b,m⟩ := optimal (ordinary _) f
  have balance := (test h).2.2 (show bdeg f ≤ 2 by omega)
  have rows (j : Fin 5) : 2/3 ≤ diff p (row j) := by
    have u := (show ∀ i, f (row i) = some true by decide) j
    have v := (show ∀ i, f (opp (row i)) = some false by decide) j
    have a := m _ _ u
    have c := m _ _ v
    norm_num [sgn] at a c
    unfold diff; linarith
  have lo := sum_le_sum (s:=univ) (fun j _ => rows j)
  unfold Balanced at balance
  rw [balance, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at lo
  unfold diff at lo
  linarith [(abs_le.mp (b topRow)).2, (abs_le.mp (b (opp topRow))).1]

theorem ordinary_lower {d : ℕ} {p : X → ℝ} (hp : Deg (ordinary (Fin 5)).coord d p)
    (err : ∀ x, |p x - (if majority x = true then 1 else 0)| ≤ 1/3) : 1 ≤ d := by
  have h := compare_degree hp err
  rw [bounded_three] at h
  omega

#check ordinary_lower
#print axioms ordinary_lower
#check ordinary_one
#print axioms ordinary_one
#check bounded_three
#print axioms bounded_three
end
end PartialComposition.Secret.Majority
