module

public import PromiseQuotientBins
public import PromisePriceDensity

@[expose] public section
noncomputable section
namespace PartialComposition.PriceQuotient
open Finset BinExtraction PriceDensity
open scoped Classical
variable {D q : ℕ}

lemma low_scale_index {j : ℕ} (small : scale j < 8*q) : j < 42*q := by
  have bound (k : ℕ) : k+1 ≤ 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have := (bound _).trans_lt small
  omega

lemma threshold_sum (dp : 0 < D) :
    (∑ j ∈ range (topBin D), 2^j*threshold D q j) ≤ 4*D + 42*q*(factor*D) := by
  have a : (∑ j ∈ range (topBin D), 2^j*(topBin D-j)) ≤ 4*D := by
    have h := cutoff_sum (topBin D)
    rw [sum_range_succ,Nat.sub_self,mul_zero,add_zero,pow_succ,topBin,pow_succ] at h
    have low := Nat.pow_log_le_self 2 dp.ne'
    unfold topBin
    omega
  let U := (range (topBin D)).filter (fun j => scale j < 8*q)
  have sub : U ⊆ range (42*q) := fun _ h => mem_range.mpr (low_scale_index (mem_filter.mp h).2)
  have b : (∑ j ∈ U, 2^j*limit D j) ≤ 42*q*(factor*D) := by
    apply (sum_le_sum (s:=U) (fun j _ => limit_bound D j)).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card sub).trans_eq (card_range _))
  simp only [threshold,Nat.mul_add,mul_ite,mul_zero,sum_add_distrib,← sum_filter]
  exact Nat.add_le_add a b

def linear := 2*(2^38*3^6+4+42*factor+1)
def constant := 8*linear^3

lemma accounting {l b u : ℕ → ℕ} {W : ℕ} (dp : 0 < D) (hq : 0 < q)
    (paid : ∀ j ∈ range (topBin D),
      q^2*(2^j*l j) ≤ spend q*u j + q^2*(2^j*threshold D q j) + 2^j*b j)
    (total : (∑ j ∈ range (topBin D), u j) ≤ 3^6*D)
    (witness : W ≤ ∑ j ∈ range (topBin D), 2*2^j*l j)
    (small : (∑ j ∈ range (topBin D), 2^j*b j) ≤ q^3*D) : W ≤ linear*q*D := by
  have p := sum_le_sum paid
  simp only [sum_add_distrib,← mul_sum] at p
  have h3 : q^2 ≤ q^3 := Nat.pow_le_pow_right hq (by decide)
  have h : q^2 * (∑ j ∈ range (topBin D), 2^j*l j) ≤
      spend q*(3^6*D)+q^2*(4*D+42*q*(factor*D))+q^3*D :=
    p.trans (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ total)
      (Nat.mul_le_mul_left _ (threshold_sum (q:=q) dp))) small)
  have e (j : ℕ) : 2*2^j*l j = 2*(2^j*l j) := Nat.mul_assoc _ _ _
  simp only [e,← mul_sum] at witness
  apply Nat.le_of_mul_le_mul_left _ (show 0 < q^2 by positivity)
  apply (Nat.mul_le_mul_left _ witness).trans
  rw [mul_left_comm]
  apply (Nat.mul_le_mul_left _ h).trans
  unfold linear spend
  nlinarith only [Nat.mul_le_mul_right D h3]

lemma optimize {P W : ℕ} (dp : 0 < D) (cap : W ≤ 2*P)
    (family : ∀ q : ℕ, 0 < q → P ≤ q^3*D → W ≤ linear*q*D) :
    W^3 ≤ constant * D^2 * P := by
  rcases le_total P D with low|high
  · have c : 8 ≤ constant := Nat.le_mul_of_pos_right _ (by unfold linear; positivity)
    calc
      _ ≤ (2*P)^3 := Nat.pow_le_pow_left cap _
      _ = 8 * P^2 * P := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul c (Nat.pow_le_pow_left low _))
  obtain ⟨q,hq,lo,hi⟩ := bracket dp high
  calc
    _ ≤ (linear*q*D)^3 := Nat.pow_le_pow_left (family q hq lo) _
    _ = linear^3 * D^2 * (q^3*D) := by ring
    _ ≤ linear^3 * D^2 * (8*P) := Nat.mul_le_mul_left _ hi
    _ = _ := by unfold constant; ring

end PartialComposition.PriceQuotient
