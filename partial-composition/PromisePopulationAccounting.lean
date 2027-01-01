module

public import PromisePriceDensity

@[expose] public section
noncomputable section
namespace PartialComposition.Population
open Finset PriceDensity BinExtraction
open scoped Classical
variable {D h j : ℕ}

/-- Logarithmic allowance for populations; the extra unit handles empty
populations and the one-population endpoint. -/
def height (h : ℕ) := Nat.log 2 (h+1) + 1
def depth (D j : ℕ) := D / 2^j

def threshold (D h j : ℕ) := 4*(h+1)*(topBin D-j+1)
def allowance (D h j : ℕ) := 2^j * min (depth D j) (threshold D h j)

lemma dimension_fit (D h j : ℕ) (le : j ≤ topBin D) :
    (depth D j+1)^h ≤ 2^(h*(topBin D-j+1)) := by
  have he : D < 2^topBin D := Nat.lt_pow_succ_log_self (by decide : 1 < 2) _
  have l : depth D j < 2^(topBin D-j) := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by rw [Nat.pow_sub_mul_pow 2 le]; exact he)
  rw [mul_comm h, pow_mul]
  exact Nat.pow_le_pow_left ((Nat.succ_le_of_lt l).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) _

lemma allowance_cap (D h j : ℕ) : allowance D h j ≤ D :=
  (Nat.mul_le_mul_left _ (min_le_left _ _)).trans (Nat.mul_div_le ..)

lemma geometric (n : ℕ) : (∑ i ∈ range n, (2:ℕ)^i) + 1 = 2^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; omega

lemma shifted (m n : ℕ) : (∑ j ∈ range m, 2^j*(m+n-j+1)) ≤ 2^m*(n+3) := by
  have e (j : ℕ) (hj : j ∈ range m) : 2^j*(m+n-j+1) = 2^j*(m-j)+2^j*(n+1) := by
    rw [← Nat.mul_add,show m+n-j+1 = m-j+(n+1) by have := mem_range.mp hj; omega]
  rw [sum_congr rfl e,sum_add_distrib,← sum_mul]
  have a := cutoff_sum m
  rw [sum_range_succ,Nat.sub_self,mul_zero,add_zero,pow_succ] at a
  have b := geometric m
  calc
    _ ≤ 2^m*2 + 2^m*(n+1) := Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

lemma allowances (dp : 0 < D) (h : ℕ) :
    (∑ j ∈ range (topBin D+1), allowance D h j) ≤ 40 * height h * D := by
  let m := topBin D - height h
  let n := topBin D - m
  have le : m ≤ topBin D := Nat.sub_le ..
  have e : m+n = topBin D := Nat.add_sub_of_le le
  have l : n ≤ height h := by unfold n m; omega
  have hp : 0 < height h := Nat.succ_pos _
  have cheap : (∑ j ∈ range m, allowance D h j) ≤ 32 * height h * D := by
    by_cases z : m = 0
    · simp [z]
    have exactN : n = height h := by unfold n m; unfold m at z; omega
    have big : (h+1)*2^m ≤ 2*D := by
      have fit : h+1 ≤ 2^n := by rw [exactN]; exact (Nat.lt_pow_succ_log_self (by decide : 1<2) (h+1)).le
      apply (Nat.mul_le_mul_right (2^m) fit).trans
      rw [← pow_add,add_comm n,e,topBin,pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 dp.ne')
    calc
      _ ≤ ∑ j ∈ range m, 4*(h+1)*(2^j*(m+n-j+1)) := by
        apply sum_le_sum
        intro j _
        rw [e]
        unfold allowance threshold
        apply (Nat.mul_le_mul_left _ (min_le_right _ _)).trans_eq
        ring
      _ ≤ 4*(h+1)*(2^m*(n+3)) := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (shifted m n)
      _ = 4*((h+1)*2^m)*(n+3) := by ring
      _ ≤ 4*(2*D)*(4*height h) := Nat.mul_le_mul (Nat.mul_le_mul_left _ big) (by omega)
      _ = _ := by ring
  have heavy : (∑ j ∈ range (n+1), allowance D h (m+j)) ≤ 2*height h*D := by
    apply (sum_le_sum (s:=range (n+1)) (fun j _ => allowance_cap D h (m+j))).trans
    rw [sum_const,card_range,smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [show topBin D+1=m+(n+1) by omega,sum_range_add]
  exact (Nat.add_le_add cheap heavy).trans (by nlinarith [Nat.zero_le (height h*D)])

end PartialComposition.Population
