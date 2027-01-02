module

public import AngularRootStream
import all AngularRootStream

@[expose] public section
namespace SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
open Finset ChartGaussian.Moments.Mass.Taylor

/-- Exact conversion of one lattice tick to jet units: 2^(2304-64).
Subtract before taking the absolute value, without any extra rounding. -/
def tickLoss (a : JetBall) (z : ℤ) : ℕ := (a.mid-z*2^2240).natAbs + a.err

def magnitude (a : JetBall) : ℕ := a.mid.natAbs + a.err

/-- Traverse the two prefixes together. A missing tick is zero; a missing
ball is the common tail. Charge the tail once rather than expanding it. -/
def accumulate (t : JetBall) : ℕ → List JetBall → List ℤ → ℕ
  | 0, _, _ => 0
  | _+1, [], [] => 1123 * magnitude t
  | k+1, [], z::zs => tickLoss t z + accumulate t k [] zs
  | k+1, a::as, [] => magnitude a + accumulate t k as []
  | k+1, a::as, z::zs => tickLoss a z + accumulate t k as zs

def loss (s : Stream) (row : List ℤ) : ℕ := accumulate s.tail 1123 s.data row

def small (s : Stream) : Bool :=
  let test := fun a => decide (magnitude a * 10^17 ≤ JetBall.scale)
  test s.tail && s.data.all test

variable {s : Stream} {p : Column} {x : ℝ} {a : JetBall}

private lemma exact_tick (z : ℤ) :
    (JetBall.scale:ℝ) * ((z:ℝ)/((2:ℤ)^64:ℤ)) = ((z*2^2240:ℤ):ℝ) := by
  rw [JetBall.scale,show 2304 = 2240+64 by decide,pow_add]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
  rw [mul_assoc,mul_div_cancel₀ _ (by positivity),mul_comm]

private lemma tickLoss_le (ha : a.Has x) (z : ℤ) :
    (JetBall.scale:ℝ) * |x - (z:ℝ)/((2:ℤ)^64:ℤ)| ≤ tickLoss a z := by
  rw [← abs_of_pos JetBall.pos,← abs_mul,mul_sub,exact_tick,
    tickLoss,Nat.cast_add,Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,add_comm]
  exact (abs_sub_le _ _ _).trans (add_le_add ha le_rfl)

private lemma tick_zero (a : JetBall) : tickLoss a 0 = magnitude a := by
  rw [tickLoss,zero_mul,sub_zero,magnitude]

private lemma accumulates (t : JetBall) {k : ℕ} (hk : k ≤ 1123) (data : List JetBall) (row : List ℤ) :
    ∑ j ∈ range k, tickLoss (data[j]?.getD t) (row[j]?.getD 0) ≤ accumulate t k data row := by
  induction k generalizing data row with
  | zero => simp only [range_zero,sum_empty,accumulate,le_refl]
  | succ k ih =>
    cases data with
    | nil =>
      cases row with
      | nil =>
        simp only [List.getElem?_nil,Option.getD_none,tick_zero,sum_const,card_range,smul_eq_mul,accumulate]
        exact Nat.mul_le_mul_right _ hk
      | cons z zs =>
        rw [accumulate,sum_range_succ',add_comm]
        exact Nat.add_le_add_left (ih (by omega) [] zs) _
    | cons a as =>
      cases row with
      | nil =>
        rw [accumulate,sum_range_succ',add_comm]
        simp only [List.getElem?_cons_zero,List.getElem?_cons_succ,List.getElem?_nil,
          Option.getD_none,Option.getD_some,tick_zero]
        simpa only [List.getElem?_nil,Option.getD_none,tick_zero] using
          Nat.add_le_add_left (ih (by omega) as []) (magnitude a)
      | cons z zs =>
        rw [accumulate,sum_range_succ',add_comm]
        exact Nat.add_le_add_left (ih (by omega) as zs) _

/-- Absolute coefficient loss in one complete off-axis quotient row. -/
theorem loss_le (hs : s.Has p) (row : List ℤ) :
    ∑ j ∈ range 1123, |p j - ((row[j]?.getD 0:ℤ):ℝ)/((2:ℤ)^64:ℤ)| ≤
      (loss s row:ℝ)/JetBall.scale := by
  rw [le_div_iff₀ JetBall.pos,mul_comm,Finset.mul_sum]
  refine (sum_le_sum fun j _ => tickLoss_le (hs j) (row[j]?.getD 0)).trans ?_
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (accumulates s.tail le_rfl s.data row)

/-- Uniform seed for geometric propagation, including indices outside the
stored prefix. -/
theorem small_le (hs : s.Has p) (h : small s = true) (j : ℕ) : |p j| ≤ 1e-17 := by
  let test := fun a => decide (magnitude a * 10^17 ≤ JetBall.scale)
  have ok : test s.tail ∧ s.data.all test := Bool.and_eq_true _ _ |>.mp h
  have hj : test (s.get j) = true := by
    unfold get
    cases he : s.data[j]? with
    | none => exact ok.1
    | some b => exact List.all_eq_true.mp ok.2 b (List.mem_of_getElem? he)
  have h₀ : magnitude (s.get j) * 10^17 ≤ JetBall.scale := of_decide_eq_true hj
  have h₁ := Nat.cast_le (α := ℝ) |>.mpr h₀
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₁
  have hb := bound (hs j)
  rw [abs_mul,abs_of_pos JetBall.pos] at hb
  apply le_of_mul_le_mul_left _ JetBall.pos
  rw [show (1e-17:ℝ) = 1/10^17 by norm_num,← mul_div_assoc,mul_one,
    le_div_iff₀ (by norm_num : (0:ℝ) < 10^17)]
  exact (mul_le_mul_of_nonneg_right hb (by norm_num)).trans h₁

end SphericalCovering.AngularLoss.AngularRoot.Cell.Expansion.Stream
