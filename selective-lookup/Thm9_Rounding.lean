module

public import Thm9_RoundingProtocol

/-! Theorem 9: real-exponent rounding for the three-message protocol. -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.ReadPrice.Rounding

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-- Real refinement factor; no rounding in the exponent. -/
def A (n r : ℕ) : ℝ := (2 : ℝ) ^ (((r : ℝ) - 1) / n)

def classes (M n r : ℕ) : ℕ := min M (max n ⌊(n : ℝ) * A n r / Real.exp 1⌋₊)

variable {M n r q : ℕ}

theorem A_pos (n r : ℕ) : 0 < A n r := by unfold A; positivity

theorem A_pow (hn : 1 ≤ n) (hr : 1 ≤ r) : A n r ^ n = (2 : ℝ) ^ (r - 1 : ℕ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [A, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hn'.ne',
    ← Real.rpow_natCast, Nat.cast_sub hr, Nat.cast_one]

theorem classes_ge (hnM : n ≤ M) (r : ℕ) : n ≤ classes M n r :=
  le_min hnM (le_max_left _ _)

theorem classes_capacity (hn : 1 ≤ n) (hnM : n ≤ M) (hr : 1 ≤ r) :
    (classes M n r).choose n ≤ 2 ^ (r - 1) := by
  let J := classes M n r
  have hj : n ≤ J := classes_ge hnM r
  rcases hj.eq_or_lt with he | hlt
  · change J.choose n ≤ _
    rw [← he, Nat.choose_self]
    exact Nat.one_le_two_pow
  have hfloor : J ≤ ⌊(n : ℝ) * A n r / Real.exp 1⌋₊ := by
    have h : J ≤ max n ⌊(n : ℝ) * A n r / Real.exp 1⌋₊ := min_le_right _ _
    omega
  have hp := A_pos n r
  have hjR : (J : ℝ) ≤ (n : ℝ) * A n r / Real.exp 1 :=
    (Nat.cast_le.mpr hfloor).trans (Nat.floor_le (by positivity))
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hratio : (J : ℝ) / n * Real.exp 1 ≤ A n r := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hnR, mul_comm (A n r)]
    exact (le_div_iff₀ (Real.exp_pos _)).mp hjR
  have hc : ((J.choose n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (r - 1 : ℕ) := by
    calc _ ≤ ((∑ j ∈ range (n + 1), J.choose j : ℕ) : ℝ) := by
            exact_mod_cast Finset.single_le_sum (f := fun j => J.choose j)
              (fun i _ => Nat.zero_le _) (show n ∈ range (n + 1) by simp)
      _ ≤ ((J : ℝ) / n) ^ n * Real.exp n := sum_choose_le hn hj
      _ = ((J : ℝ) / n * Real.exp 1) ^ n := by rw [mul_pow, ← Real.exp_nat_mul, mul_one]
      _ ≤ A n r ^ n := pow_le_pow_left₀ (by positivity) hratio _
      _ = _ := A_pow hn hr
  exact_mod_cast hc

theorem classes_lower (hn : 1 ≤ n) (hnM : n ≤ M) (h : classes M n r ≠ M) :
    (n : ℝ) * A n r / (2 * Real.exp 1) ≤ classes M n r := by
  have hJ : 1 ≤ classes M n r := hn.trans (classes_ge hnM r)
  have hf : ⌊(n : ℝ) * A n r / Real.exp 1⌋₊ ≤ classes M n r := by
    unfold classes at *
    omega
  have hfR : (n : ℝ) * A n r / Real.exp 1 < (classes M n r : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).trans_le (by gcongr)
  have hJR : (1 : ℝ) ≤ classes M n r := by exact_mod_cast hJ
  rw [div_le_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ (Real.exp_pos _)).mp hfR,
    mul_le_mul_of_nonneg_right hJR (Real.exp_nonneg 1)]

theorem blocks_lower (hn : 1 ≤ n) (hq : n ≤ q) :
    (q : ℝ) / (2 * n) ≤ (↑(q / n) : ℝ) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ (by positivity)]
  have hmul := Nat.mul_le_mul_left n (Nat.div_pos hq hn)
  rw [Nat.mul_one] at hmul
  have h : q ≤ q / n * (2 * n) := by
    have he := Nat.div_add_mod q n
    have hm := Nat.mod_lt q hn
    rw [← Nat.mul_assoc, Nat.mul_comm (q / n) 2, Nat.mul_assoc, Nat.mul_comm (q / n) n]
    omega
  exact_mod_cast h

theorem ceiling_bound (hn : 1 ≤ n) (hnM : n ≤ M) (hq : n ≤ q) (h : classes M n r ≠ M) :
    (⌈(M : ℝ) / ((classes M n r : ℝ) * ↑(q / n))⌉₊ : ℝ) ≤
      1 + 4 * Real.exp 1 * M / ((q : ℝ) * A n r) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hqR : (0 : ℝ) < q := by exact_mod_cast hn.trans hq
  have hJ : 1 ≤ classes M n r := hn.trans (classes_ge hnM r)
  have hk : 1 ≤ q / n := Nat.div_pos hq hn
  have hp := A_pos n r
  have hprod := mul_le_mul (classes_lower hn hnM h) (blocks_lower hn hq)
    (by positivity) (by positivity)
  have hkey : (q : ℝ) * A n r ≤ 4 * Real.exp 1 * ((classes M n r : ℝ) * ↑(q / n)) := by
    field_simp at hprod
    linarith
  refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
  rw [add_comm _ (1 : ℝ)]
  apply add_le_add_right
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hkey (Nat.cast_nonneg (α := ℝ) M)]

variable {b B t : ℕ}

theorem paperDesign (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t) (hnM : n0 b B t ≤ 2 ^ b)
    (hq : n0 b B t ≤ q) : Design b B t q r (classes (2 ^ b) (n0 b B t) r) :=
  ⟨hr, hn, hq, classes_ge hnM r, classes_capacity hn hnM hr⟩

/-- Paper, Theorem 9, matching communication with real `A`, floor `J` and
`k = q / n`. The same protocol witnesses all the finite bounds. -/
theorem protocol9_rounded (b B t q r : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t)
    (hnM : n0 b B t ≤ 2 ^ b) (hq : n0 b B t ≤ q) :
    let n := n0 b B t
    let J := classes (2 ^ b) n r
    let k := q / n
    let h := occupiedHeight (block (b := b) J k)
    let D := paperDesign hr hn hnM hq
    Legal9 b B t r q (skel9 b B t q r) D.encoder D.decoder ∧
    J.choose n ≤ 2 ^ (r - 1) ∧ n * k ≤ q ∧
    h ≤ ⌈(2 : ℝ) ^ b / ((J : ℝ) * k)⌉₊ ∧
    (3 * (h : ℝ)) ^ (-(n : ℝ) / 2) ≤ corr9 D.encoder D.decoder ∧
    (J = 2 ^ b → h = 1 ∧ Exact9 D.encoder D.decoder) ∧
    (J ≠ 2 ^ b → (h : ℝ) ≤ 1 + 4 * Real.exp 1 * (2 : ℝ) ^ b / ((q : ℝ) * A n r)) := by
  intro n J k h D
  have hh := height_le b (hn.trans D.hJ) D.kpos
  have hcost : n * k ≤ q := by rw [Nat.mul_comm]; exact Nat.div_mul_le_self q n
  refine ⟨D.legal, D.hbits, hcost, hh, D.correlation, ?_, ?_⟩
  · intro he
    have hN : 2 ^ b ≤ J * k := he.symm.le.trans (Nat.le_mul_of_pos_right J D.kpos)
    have hc : ⌈(2 : ℝ) ^ b / ((J : ℝ) * k)⌉₊ ≤ 1 := by
      rw [Nat.ceil_le, Nat.cast_one, div_le_iff₀ (by
        have : 0 < J := hn.trans D.hJ
        have : 0 < k := D.kpos
        positivity), one_mul]
      exact_mod_cast hN
    exact ⟨le_antisymm (hh.trans hc) (occupiedHeight_pos _), D.exact_of_fine hN⟩
  · intro he
    have hc := ceiling_bound hn hnM hq he
    rw [Nat.cast_pow, Nat.cast_ofNat] at hc
    exact (Nat.cast_le.mpr hh).trans hc

theorem Cstar9_lower_rounded (b B t q r : ℕ) (hr : 1 ≤ r) (hn : 1 ≤ n0 b B t)
    (hnM : n0 b B t ≤ 2 ^ b) (hq : n0 b B t ≤ q) :
    let n := n0 b B t
    let J := classes (2 ^ b) n r
    let h := occupiedHeight (block (b := b) J (q / n))
    (3 * (h : ℝ)) ^ (-(n : ℝ) / 2) ≤ Cstar9 b B t r q := by
  have D := paperDesign hr hn hnM hq
  exact D.correlation.trans (le_Cstar9 ⟨_, _, _, D.legal, rfl⟩)

#print axioms classes_capacity
#print axioms protocol9_rounded
#print axioms Cstar9_lower_rounded

end

end SelectiveLookup.ReadPrice.Rounding
