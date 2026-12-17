module

public import Programs
public import PrimeDensity
public import BudgetRate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace GrowingBudget.Program
open Finset Real Filter

variable {m N T : ℕ} (P : Program m N)

def Complete (T : ℕ) := ∀ x, (value x).Prime → P.Accept T x

def Sound (T : ℕ) := ∀ x, P.Accept T x → ∀ q : ℕ, q.Prime → q ≤ 2^((m+1)/6) → ¬ q ∣ value x

/-- Binary log size plus binary log inverse deadline density. -/
def cost (T : ℕ) := (log N + log ((2:ℝ)^m / (P.accepted T).card)) / log 2

/-- `1/ρ ≤ 3n`, for the actual deadline acceptance set, with `n=m+1`. -/
theorem accepted_density (hm : 20 ≤ m) (hp : P.Complete T) :
    2^m ≤ 3 * (m+1) * (P.accepted T).card := by
  apply (dyadic_density m hm).trans
  apply Nat.mul_le_mul_left
  let encode := fun p : ℕ => digits m (Fin.ofNat (2^m) (p-2^m))
  have he (p : ℕ) (hx : p ∈ primeBin (2^m)) : value (encode p) = p := by
    obtain ⟨h,hprime⟩ := mem_filter.mp hx
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    have lt : p < 2*2^m := by
      have le : 2 < 2^m := by nlinarith [power_dominates m hm]
      apply lt_of_le_of_ne hu
      intro eq
      have hd : 2 ∣ p := eq.symm ▸ dvd_mul_right _ _
      rcases (Nat.dvd_prime hprime).mp hd with hf | hf <;> omega
    simp only [encode, value, Equiv.symm_apply_apply, Fin.val_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  apply card_le_card_of_injOn encode
  · intro p hx
    rw [mem_coe, mem_accepted]
    apply hp
    rw [he p hx]
    exact (mem_filter.mp hx).2
  · intro a ha b hb h
    exact (he a ha).symm.trans ((congrArg value h).trans (he b hb))

theorem accepted_nonempty (hm : 20 ≤ m) (hp : P.Complete T) : (P.accepted T).Nonempty := by
  have h := P.accepted_density hm hp
  by_contra he
  rw [not_nonempty_iff_eq_empty.mp he, card_empty, mul_zero] at h
  exact (by positivity : 0 < (2:ℕ)^m).not_ge h

theorem cost_upper {d : ℕ} (hm : 20 ≤ m) (hp : P.Complete T) (hs : N ≤ (m+1)^d) :
    P.cost T ≤ (2*((d:ℝ)+2)) * log (m+1) := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt P.source.isLt
  have ha : 0 < ((P.accepted T).card : ℝ) := by exact_mod_cast card_pos.mpr (P.accepted_nonempty hm hp)
  have hm' : (20:ℝ) ≤ m := by exact_mod_cast hm
  have hsize := log_le_log hN (show (N:ℝ) ≤ (m+1)^d by exact_mod_cast hs)
  rw [log_pow] at hsize
  have dens : (2:ℝ)^m / (P.accepted T).card ≤ 3 * (m+1) := by
    rw [div_le_iff₀ ha]; exact_mod_cast P.accepted_density hm hp
  have hden := log_le_log (by positivity) dens
  rw [log_mul (by norm_num) (by positivity)] at hden
  have h3 := log_le_log (by norm_num : (0:ℝ) < 3) (show (3:ℝ) ≤ m+1 by linarith)
  unfold cost
  rw [div_le_iff₀ (by positivity : 0 < log 2)]
  have nl := log_nonneg (show (1:ℝ) ≤ m+1 by linarith)
  nlinarith only [hden, hsize, h3, mul_le_mul_of_nonneg_left half_le_log_two
    (show 0 ≤ 2*((d:ℝ)+2)*log (m+1) by positivity)]

/-- Consequence of the exact finite bound at the actual normalized deadline.
The threshold depends only on the degree, not on the program or deadline. -/
theorem polynomial_time_lower_bound (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ {N T : ℕ} (P : Program m N), N ≤ (m+1)^d →
      P.Complete T → (m:ℝ) / tower (max 1 ((T:ℝ)/m)) ≤ P.cost T →
      rateConstant * timeScale (m+1) ≤ T := by
  filter_upwards [eventually_ge_atTop 20, invert_budget (4*((d:ℝ)+2)) (by positivity)]
    with m hm hinv N T P hs hp hb
  apply hinv T
  have hm' : (20:ℝ) ≤ m := by exact_mod_cast hm
  have ht : 0 < tower (max 1 ((T:ℝ)/m)) := exp_pos _
  have hb' := (div_le_iff₀ ht).mp (hb.trans (P.cost_upper hm hp hs))
  nlinarith only [hm',hb']

#print axioms accepted_density
#print axioms polynomial_time_lower_bound
end GrowingBudget.Program
