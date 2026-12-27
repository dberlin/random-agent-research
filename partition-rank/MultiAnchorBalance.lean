module

public import MultiAnchorDigits
public import MultiAnchorBlock

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Finset Real

variable {k r : ℕ}

def Balanced (k b : ℕ) (n : Fin k → ℕ) :=
  (∑ i, n i) = b ∧ ∀ i, n i = b / k ∨ n i = b / k + 1

theorem balance (hk : 0 < k) (b : ℕ) : ∃ n, Balanced k b n := by
  let q : Fin (b % k) ↪ Fin k := ⟨Fin.castLE (Nat.mod_lt b hk).le,by intro x y e; simpa using e⟩
  let s := univ.map q
  have hs : s.card = b % k := by simp [s]
  refine ⟨fun i => (if i ∈ s then 1 else 0) + b/k,?_,?_⟩
  · rw [sum_add_distrib]; simp [hs,Nat.mod_add_div]
  · intro i; by_cases h : i ∈ s <;> simp [h,add_comm]

def lists (k b : ℕ) : Fin k → ℕ :=
  if h : 0 < k then (balance h b).choose else fun _ => 0

theorem balanced (hk : 0 < k) (b : ℕ) : Balanced k b (lists k b) := by
  rw [lists,dite_eq_left hk]; exact (balance hk b).choose_spec

def digitPrice (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => price (lists k b)

def exactCost (k : ℕ) (S : Finset ℕ) := ∑ a ∈ S, digitPrice k a

theorem digit_eq (hk : 0 < k) (b : ℕ) :
    (digitPrice k (b+1) : ℝ) = 2^(b+1) * ∏ i, (1 + (lists k b i : ℝ)/2) := by
  have h := price_eq (lists k b)
  rw [(balanced hk b).1,Fintype.card_fin] at h
  have e : (2:ℝ)^k * (digitPrice k (b+1) : ℝ) =
      2^(b+1) * ∏ i, ((lists k b i : ℝ) + 2) := by unfold digitPrice; exact_mod_cast h
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^k ≠ 0)
  rw [e,mul_left_comm ((2:ℝ)^k),← show ∏ _i : Fin k, (2:ℝ) = 2^k by simp,← prod_mul_distrib]
  congr 1; apply prod_congr rfl; intros; ring

theorem digit_lower (hk : 0 < k) (a : ℕ) : (2:ℝ)^a * leading k a ≤ digitPrice k a := by
  cases a with
  | zero => simp [digitPrice,leading,zero_pow hk.ne']
  | succ b =>
    rw [digit_eq hk,leading]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [← show ∏ _i : Fin k, ((b+1:ℕ):ℝ) / (2*k) = (((b+1:ℕ):ℝ)/(2*k))^k by
      rw [prod_const,card_univ,Fintype.card_fin]]
    apply prod_le_prod₀ (fun _ _ => by positivity)
    intro i _
    have le : b/k ≤ lists k b i := by rcases (balanced hk b).2 i with e|e <;> omega
    have n : b+1 ≤ (lists k b i+2)*k := by
      have h := Nat.mod_lt b hk
      have e := Nat.mod_add_div b k
      nlinarith [Nat.mul_le_mul_left k le]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*k)).mpr
    have n' : (((b+1:ℕ):ℝ)) ≤ ((lists k b i:ℝ)+2)*k := by exact_mod_cast n
    linarith only [n']

theorem cost_lower (hk : 0 < k) (hr : 0 < r) {S : Finset ℕ} (h : ∑ a ∈ S, 2^a = r) :
    r * leading k (bits r) - 4 * r * (1+bits r)^(k-1) ≤ (exactCost k S : ℝ) := by
  let B := (1+bits r)^(k-1)
  have point (a) (ha : a ∈ S) : (2:ℝ)^a * leading k (bits r) - 2^a * (bits r - a) * B ≤
      digitPrice k a := by
    have le : 2^a ≤ r := (single_le_sum (f := fun i => (2:ℕ)^i) (fun _ _ => Nat.zero_le _) ha).trans_eq h
    have g := leading_gap hk (Nat.cast_nonneg a) ((log_pow_two a).symm.le.trans (bits_mono le))
    apply le_trans _ (digit_lower hk a)
    unfold B; linarith only [mul_le_mul_of_nonneg_left g (by positivity : (0:ℝ) ≤ 2^a)]
  have all := sum_le_sum point
  rw [sum_sub_distrib,← sum_mul,← sum_mul,show ∑ a ∈ S, (2:ℝ)^a = r by exact_mod_cast h] at all
  rw [exactCost,Nat.cast_sum]
  exact (sub_le_sub le_rfl (mul_le_mul_of_nonneg_right (deficit hr h)
    (pow_nonneg (add_nonneg zero_le_one (bits_nn _)) _))).trans all

end Anchor.Multi
end
