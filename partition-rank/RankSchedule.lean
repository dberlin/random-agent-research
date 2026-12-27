module

public import RankSequential

@[expose] public section
namespace PartitionRank.Release

/-- Plan backwards from an integral reciprocal accuracy. A release uses
`points` scalar samples along each ray, and asks its input for `demand`.
Neither changes the number of equations or the cost of the correction. -/
def divisor (k M : ℕ) := 2 * M * 2^k * 2^k

def points (k b M : ℕ) := (b * divisor k M + 1) * k + 1

def demand (k b M : ℕ) := 2 * M * 2^k * points k b M

def needs (k : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, M => (0,M)
  | h+1, b, M =>
    let r := needs k h (b * 2^k) M
    (max r.1 (points k b r.2),demand k b r.2)

def charges (k : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, b => (b+1)*2^k + (k+1)*(2*k+1)*b + charges k h (b * 2^k)

theorem needs_pos (k h b M : ℕ) (hm : 0 < M) : 0 < (needs k h b M).2 := by
  induction h generalizing b with
  | zero => exact hm
  | succ h ih =>
    have h := ih (b * 2^k)
    simp only [needs,demand,points]
    positivity

theorem enough {k h b M p j : ℕ} (hh : h ≤ k) (hj : j ≤ b*p) (hm : 0 < M) :
    (j + (p / divisor k M + 1)) * h < points k b M * (p / divisor k M + 1) := by
  let z := p / divisor k M + 1
  have h0 : 0 < divisor k M := by unfold divisor; positivity
  have small : p ≤ divisor k M * z := (Nat.lt_mul_div_succ p h0).le
  have le : j + z ≤ (b * divisor k M + 1) * z := by
    rw [add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add_right (hj.trans (Nat.mul_le_mul_left _ small)) _
  apply lt_of_le_of_lt (Nat.mul_le_mul le hh)
  change _ < points k b M * z
  rw [points,add_mul ((b * divisor k M + 1) * k) 1 z,one_mul,mul_right_comm _ z k]
  exact Nat.lt_add_of_pos_right (Nat.succ_pos _)

theorem amplify {k h b M p m : ℕ} (hh : h ≤ k) (input : demand k b M * m ≤ p) :
    M * (2^h * (2^h * (p / divisor k M)) + (2^h * points k b M) * m) ≤ p := by
  have e := Nat.pow_le_pow_right (by decide : 0 < 2) hh
  have a : 2 * M * (2^h * (2^h * (p / divisor k M))) ≤ p := by
    apply le_trans _ (Nat.mul_div_le p (divisor k M))
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul e (Nat.mul_le_mul_right _ e))).trans_eq ?_
    unfold divisor; ring
  have c : 2 * M * ((2^h * points k b M) * m) ≤ p := by
    unfold demand at input
    rw [mul_assoc (2*M) _ (points k b M),mul_assoc (2*M)] at input
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ e))).trans input
  have r := Nat.add_le_add a c
  rw [← mul_add,mul_assoc,← two_mul p] at r
  exact Nat.le_of_mul_le_mul_left r (by decide)

end PartitionRank.Release
