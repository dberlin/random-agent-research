module
public import WeightedGroups
public import WeightedLift
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace PartialComposition.Weighted
open Finset
variable {N : ℕ}

def energy (v : Fin N → ℝ) (m : ℕ) :=
  ∑ i ∈ univ.filter (fun i : Fin N => m ≤ i.val), v i ^ 2

private theorem energy_nn (v : Fin N → ℝ) (m : ℕ) : 0 ≤ energy v m :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- The reciprocal of the tail multiplier, zero for a null tail. -/
def price (v : Fin N → ℝ) (m : ℕ) := Real.sqrt (m * energy v m) / m

private theorem price_nn (v : Fin N → ℝ) (m : ℕ) : 0 ≤ price v m :=
  div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

def scale (v : Fin N → ℝ) (m : ℕ) (i : Fin N) : ℝ :=
  if i.val < m ∨ v i = 0 then 1 else Real.sqrt (v i / price v m)

/-- Positive-side zeros alone carry a minus sign. Free coordinates use unit scale. -/
def bitFactor (v : Fin N → ℝ) (m : ℕ) (side : Bool) (x : Cube (Fin N)) (i : Fin N) : ℝ :=
  if x i then (scale v m i)⁻¹ else if side then -scale v m i else scale v m i

private theorem scale_pos (v : Fin N → ℝ) (m : ℕ) (i : Fin N)
    (hv : ∀ j, 0 ≤ v j) (hm : 0 < m) : 0 < scale v m i := by
  unfold scale
  split
  · exact zero_lt_one
  next h =>
    obtain ⟨hi,hn⟩ := not_or.mp h
    have he : 0 < energy v m := (sq_pos_of_ne_zero hn).trans_le
      (single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _)
        (mem_filter.mpr ⟨mem_univ i, le_of_not_gt hi⟩))
    have hp : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact Real.sqrt_pos.2 (div_pos (lt_of_le_of_ne (hv i) (Ne.symm hn))
      (div_pos (Real.sqrt_pos.2 (mul_pos hp he)) hp))

theorem bitFactor_mul (v : Fin N → ℝ) (m : ℕ) (x y : Cube (Fin N)) (i : Fin N)
    (hv : ∀ j, 0 ≤ v j) (hm : 0 < m) (h : x i ≠ y i) :
    bitFactor v m false x i * bitFactor v m true y i =
      (if y i then 1 else 0) - (if x i then 1 else 0) := by
  have hs := (scale_pos v m i hv hm).ne'
  cases hx : x i <;> cases hy : y i <;> simp [bitFactor, hx, hy, hs] at h ⊢

/-- With both counts bounded, disagreement itself rules out radius zero. -/
theorem bitFactor_mul_of_counts (v : Fin N → ℝ) (m : ℕ) (x y : Cube (Fin N)) (i : Fin N)
    (hv : ∀ j, 0 ≤ v j) (hx : (sites x).card ≤ 2*m) (hy : (sites y).card ≤ 2*m)
    (h : x i ≠ y i) :
    bitFactor v m false x i * bitFactor v m true y i =
      (if y i then 1 else 0) - (if x i then 1 else 0) := by
  refine bitFactor_mul v m x y i hv ?_ h
  have hp (z : Cube (Fin N)) (hz : z i = true) : 0 < (sites z).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hz⟩⟩
  cases he : x i
  · have := hp y (by cases hf : y i <;> simp_all)
    omega
  · have := hp x he
    omega

private theorem tail_bound (v : Fin N → ℝ) (m : ℕ) :
    energy v m / price v m ≤ Real.sqrt (m * energy v m) := by
  unfold price
  by_cases hz : Real.sqrt (m * energy v m) = 0
  · simp [hz]
  rw [div_div_eq_mul_div, div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)),
    ← sq, Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (energy_nn v m)), mul_comm]

private theorem coord_bound (v : Fin N → ℝ) (m : ℕ) (side : Bool) (x : Cube (Fin N))
    (hv : ∀ j, 0 ≤ v j) (i : Fin N) :
    v i * bitFactor v m side x i ^ 2 ≤
      ((if i.val < m then v i else 0) + (if m ≤ i.val then v i ^ 2 / price v m else 0)) +
        (if x i then price v m else 0) := by
  have hd := price_nn v m
  by_cases hi : i.val < m
  · cases side <;> cases hx : x i <;> simp [bitFactor, scale, hi, not_le.mpr hi, hx, hd]
  by_cases hz : v i = 0
  · cases x i <;> simp [hz, hd]
  have hs := Real.sq_sqrt (div_nonneg (hv i) hd)
  cases hx : x i
  · cases side <;> simp [bitFactor, scale, hx, hi, le_of_not_gt hi, hz, hs, ← mul_div_assoc, ← pow_two]
  · simp only [bitFactor, scale, hx, hi, hz, false_or, ite_false, ite_true, le_of_not_gt hi,
      inv_pow, hs, inv_div, zero_add]
    rw [mul_div_cancel₀ _ hz]
    exact le_add_of_nonneg_left (div_nonneg (sq_nonneg _) hd)

theorem bitFactor_cost (v : Fin N → ℝ) (m : ℕ) (side : Bool) (x : Cube (Fin N))
    (hv : ∀ i, 0 ≤ v i) (hx : (sites x).card ≤ 2*m) :
    ∑ i, v i * bitFactor v m side x i ^ 2 ≤ 3 * gauge v m := by
  refine (sum_le_sum (s := univ) (fun i _ => coord_bound v m side x hv i)).trans ?_
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter,
    ← sum_div, sum_const, nsmul_eq_mul]
  have hcard : ((sites x).card : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hx
  have hpay := mul_le_mul_of_nonneg_right hcard (price_nn v m)
  have hmul : (m : ℝ) * price v m = Real.sqrt (m * energy v m) := by
    by_cases h : m = 0
    · simp [h]
    exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr h)
  rw [mul_assoc, hmul] at hpay
  have hhead : 0 ≤ ∑ i ∈ univ.filter (fun i : Fin N => i.val < m), v i :=
    sum_nonneg fun i _ => hv i
  unfold gauge
  have ht := tail_bound v m
  unfold sites at hpay
  unfold energy at ht hpay
  linarith only [ht, hpay, hhead]

#check bitFactor_mul
#print axioms bitFactor_mul
#check bitFactor_mul_of_counts
#print axioms bitFactor_mul_of_counts
#check bitFactor_cost
#print axioms bitFactor_cost
end PartialComposition.Weighted
