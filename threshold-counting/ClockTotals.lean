module

public import ClockCompress

@[expose] public section
namespace ThresholdCounting.ClockTotals
open ProductPanel

private theorem reads_power {X m a b : ℕ} (big : 2 ≤ X) (hm : m ≤ X^a)
    (cost : 3*a+12 ≤ b) : SizedRun.storeReads m ≤ X^b := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 m a 0 := ⟨by simpa using hm⟩
  exact Pw.bound1 X _ big (by omega)

/-- Scanning a stored list at the square of the compression scale. -/
theorem reads {X m : ℕ} (big : 2 ≤ X) (hm : m ≤ (X^133)^2) :
    SizedRun.storeReads m ≤ X^1000 := by
  rw [← pow_mul] at hm
  exact reads_power big hm (by decide)

/-- Collect the charges before comparing powers. No coefficient here
stands for a missing pass: the two reads and scope pass cost `c` each. -/
private theorem combine {a b c r v w z : ℕ} (ha : a ≤ z) (hb : b ≤ z) (hc : c ≤ z)
    (hr : r ≤ z) (hv : v ≤ z) (hw : w ≤ z) :
    a + (a + (b + (3*c + r + v + w))) ≤ 9*z := by omega

private theorem shift {X a b j : ℕ} (pos : 1 ≤ X) (h : 2*a+b ≤ j) :
    (X^a)^2 * X^b ≤ X^j := by
  rw [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right pos (by omega)

private theorem absorb {X u v : ℕ} (big : 2 ≤ X) (h : u+4 ≤ v) : 9*X^u ≤ X^v := by
  have nine := (by decide : 9 ≤ 2^4).trans (Nat.pow_le_pow_left big 4)
  refine (Nat.mul_le_mul_right _ nine).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by omega) (by omega)

private theorem charges {X q j r : ℕ} (big : 2 ≤ X) (hj : j ≤ 32)
    (large : 400 ≤ 133*q) (cover : r ≤ 133*q) :
    X^60 + (X^60 + (X^256 + (3*X^r + (X^133)^q +
      (X^133)^2*(X^133+1) + (X^133)^2*X^j))) ≤ 9*X^(133*q) := by
  have pos : 1 ≤ X := by omega
  have overhead : X^133 + 1 ≤ X^134 := by
    have one := Nat.one_le_pow 133 X pos
    calc X^133 + 1 ≤ X^133 * 2 := by omega
      _ ≤ X^133 * X := Nat.mul_le_mul_left _ big
      _ = X^134 := (pow_succ X 133).symm
  exact combine (Nat.pow_le_pow_right pos (by omega)) (Nat.pow_le_pow_right pos (by omega))
    (Nat.pow_le_pow_right pos cover) (pow_mul X 133 q).symm.le
    ((Nat.mul_le_mul_left _ overhead).trans (shift pos (by omega))) (shift pos (by omega))

/-- Final cost of a full run. The per-output exponent is 23 for literal
inputs and 32 for succinct summands and supplied integer scores. -/
theorem total (X d : ℕ) (big : 2 ≤ X) {j : ℕ} (hj : j ≤ 32) :
    X^60 + (X^60 + (X^256 + (3*X^1000 + (X^133)^(KK*(2^(d+1)-1)) +
      (X^133)^2*(X^133+1) + (X^133)^2*X^j))) ≤ X^(18620 * 2^d) := by
  let u := 133*(KK*(2^(d+1)-1))
  have budget : 1000 ≤ u ∧ u+4 ≤ 18620*2^d := by
    have := Nat.one_le_two_pow (n := d)
    unfold u KK
    rw [pow_succ]
    omega
  exact (charges big hj ((by decide : 400 ≤ 1000).trans budget.1) budget.1).trans
    (absorb big budget.2)

end ThresholdCounting.ClockTotals
