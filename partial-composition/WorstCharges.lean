module

public import WorstLocal

@[expose] public section
noncomputable section
namespace PartialComposition.Secret.Linear.Worst
open Finset
open scoped Classical
variable {N : ℕ} {X : Board N} {l : List ℕ}

/-- A surcharge is available only between two interior expansions. -/
def extra (enabled : Bool) (l : List ℕ) : ℝ := if enabled = true ∧ l ≠ [] then 1/25 else 0

def factor (X : Board N) (enabled : Bool) (l : List ℕ) : ℝ := amount X l + extra enabled l

lemma extra_range (enabled : Bool) (l : List ℕ) : 0 ≤ extra enabled l ∧ extra enabled l ≤ 1/25 := by
  unfold extra; split <;> norm_num

lemma counts (h : Separated X) (r : Room N l) :
    38*(groups N:ℝ) ≤ 100*amount X l ∧ 100*(amount X l:ℝ) ≤ 40*groups N := by
  exact_mod_cast limits h r

lemma factor_limits (h : Separated X) (r : Room N l) (enabled : Bool) :
    0 < factor X enabled l ∧ 26/25 * factor X enabled l < 42/100 * groups N ∧
    factor X enabled l / 10 < 38/100 * groups N := by
  have a := counts h r
  have price : 128 * labels N ≤ groups N := Nat.le_pow_clog (by decide : 1 < 2) _
  have nonempty : 0 < labels N := (Nat.zero_le _).trans_lt (targetIndex r).isLt
  have g : (128:ℝ) ≤ groups N := by
    exact_mod_cast (Nat.le_mul_of_pos_right 128 nonempty).trans price
  have e := extra_range enabled l
  unfold factor
  constructor
  · linarith
  constructor <;> linarith

variable {I : Type} [Fintype I] {C : ℝ} {w : I → ℝ}

def heavy (C : ℝ) (w : I → ℝ) := univ.filter fun i => C ≤ w i

lemma charge (nn : ∀ i, 0 ≤ w i) (C : ℝ) : ((heavy C w).card:ℝ)*C ≤ ∑ i, w i := by
  calc
    _ = ∑ _i ∈ heavy C w, C := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ heavy C w, w i := sum_le_sum fun _ hi => (mem_filter.mp hi).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => nn i

lemma remainder (nn : ∀ i, 0 ≤ w i) (i : I) :
    w i - (if i ∈ heavy C w then C else 0) ≤ (∑ j, w j) - (heavy C w).card*C := by
  let f := fun j => w j - (if j ∈ heavy C w then C else 0)
  have pos (j) : 0 ≤ f j := by
    unfold f
    split
    · exact sub_nonneg.mpr (mem_filter.mp (by assumption : j ∈ heavy C w)).2
    simpa using nn j
  refine (single_le_sum (f:=f) (fun j _ => pos j) (mem_univ i)).trans_eq ?_
  unfold f
  rw [sum_sub_distrib,sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul]

lemma finite_count {p : ℕ} (hn : ∀ i, 0 ≤ w i) (hc : 0 < C)
    (lt : ∑ j, w j < (p:ℝ)/100*(groups N:ℝ)*C) : 100*(heavy C w).card < p*groups N := by
  have h := lt_of_le_of_lt (charge hn C) lt
  have e := lt_of_mul_lt_mul_right h hc.le
  have u : 100*((heavy C w).card:ℝ) < (p:ℝ)*groups N := by linarith
  exact_mod_cast u

end PartialComposition.Secret.Linear.Worst
