module

public import DenseHCEnergy

@[expose] public section

namespace DenseHC.Factor.Approx
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {A R G E F : DGraph V} {d : ℕ} {θ : ℝ}

structure Eligible (G A E : DGraph V) (d : ℕ) (θ : ℝ) : Prop where
  sub : Contains G E
  high : ∀ i j, G i j → θ * Nat.card V / 2 ≤ gain A d i j → E i j
  low : ∀ i j, E i j → 3 * θ * Nat.card V / 8 ≤ gain A d i j

theorem Eligible.many (h : Eligible G A E d θ) (ha : Contains G A) (hr : Contains G R)
    (reg : Regular R d) (hd : d ≤ Nat.card V) (pos : 0 < θ) (hn : 0 < Nat.card V)
    (large : θ * (Nat.card V : ℝ) ^ 3 < energy A d) :
    θ * (Nat.card V : ℝ) ^ 2 / 4 < entries E := by
  let n : ℝ := Nat.card V
  have np : 0 < n := by unfold n; positivity
  have bound : ∀ i j, @ite ℝ (¬ (A i j ↔ R i j)) (Classical.propDecidable _) (gain A d i j) 0 ≤
      θ * n / 2 + 2 * n * ind (E i j) := by
    intro i j
    have nn := mul_nonneg (by linarith : 0 ≤ 2 * n) (ind_nonneg (E i j))
    split
    · rename_i diff
      by_cases e : E i j
      · rw [ind,ite_eq_left e]
        have g : gain A d i j ≤ 2 * n := high_gain A hd i j
        linarith [mul_pos pos np]
      have actual : G i j := by
        by_cases a : A i j
        · exact ha _ _ a
        exact hr _ _ (Classical.byContradiction fun b => diff (iff_of_false a b))
      exact (le_of_not_ge (fun le => e (h.high _ _ actual le))).trans (le_add_of_nonneg_right nn)
    · linarith [mul_pos pos np]
  have total := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => bound i j
  change value A (fun i j => ¬ (A i j ↔ R i j)) d ≤ _ at total
  rw [value_diff A reg] at total
  simp_rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum] at total
  have eq : (Fintype.card V : ℝ) = n := by unfold n; rw [Nat.card_eq_fintype_card]
  rw [eq,← entries_sum] at total
  change θ * n ^ 3 < _ at large
  change θ * n ^ 2 / 4 < _
  apply lt_of_mul_lt_mul_left _ np.le
  linarith only [total,large]

/-- Both copies of each flip are charged even when other signed changes cancel. -/
theorem line_change (A P : V → Prop) (d : ℕ) {z : ℝ} (cap : size P ≤ z) :
    ((size (fun i => ¬ (A i ↔ P i)) - d) - (size A - d)) ^ 2 ≤ z * size P := by
  let B := fun i => ¬ (A i ↔ P i)
  have l : size A ≤ size B + size P := by
    apply size_union_le
    intro i a
    exact or_iff_not_imp_right.mpr fun p e => p (e.mp a)
  have r : size B ≤ size A + size P := by
    apply size_union_le
    intro i b
    exact or_iff_not_imp_right.mpr fun np => Classical.byContradiction fun na => b (iff_of_false na np)
  have sq := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
  change ((size B - d) - (size A - d)) ^ 2 ≤ _
  linarith only [sq,mul_le_mul_of_nonneg_right cap (size_nonneg P)]

theorem Eligible.drop (h : Eligible G A E d θ) (sub : Contains E F)
    (rows : ∀ i, size (F i) ≤ θ * Nat.card V / 4)
    (cols : ∀ j, size (fun i => F i j) ≤ θ * Nat.card V / 4) :
    energy (toggle A F) d + θ * Nat.card V * entries F / 4 ≤ energy A d := by
  let z := θ * Nat.card V / 4
  have rr : (∑ i, (row (toggle A F) d i - row A d i) ^ 2) ≤ z * entries F := by
    rw [entries,mul_sum]
    exact sum_le_sum fun i _ => line_change (A i) (F i) d (rows i)
  have cc : (∑ j, (col (toggle A F) d j - col A d j) ^ 2) ≤ z * entries F := by
    rw [entries_col,mul_sum]
    exact sum_le_sum fun j _ => line_change (fun i => A i j) (fun i => F i j) d (cols j)
  have lower : 3 * θ * Nat.card V / 8 * entries F ≤ value A F d := by
    rw [entries_sum,mul_sum]
    apply sum_le_sum
    intro i _
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    by_cases e : F i j
    · simpa only [ind,ite_eq_left e,mul_one] using h.low i j (sub _ _ e)
    · simp [ind,e]
  rw [energy_change]
  unfold z at rr cc
  linarith only [rr,cc,lower]

end DenseHC.Factor.Approx
