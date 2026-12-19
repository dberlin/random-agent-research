module
public import TwoStage
public import PeakVisits
public import OrderedEntropy

@[expose] public section
namespace CriticalOverlap
noncomputable section
open Real Finset
open scoped Classical

variable {n : ℕ}

/-- Changing the suffix law at the realized first record cancels the survival
weight. Impossible records contribute zero, so this need only be an inequality. -/
lemma record_change (p : Source n) (m : Mask n) (v : Time n → ℝ) (hv : ∀ t, 0 ≤ v t) :
    expect p (fun x => v (tau p m x) / survival p m (tau p m x)) ≤
      ∑ t, prob p (Record p m t) * v t := by
  rw [expect, ← sum_fiberwise univ (tau p m)]
  refine sum_le_sum fun t _ => ?_
  calc
    _ = cell (mass p) (tau p m) t * (v t / survival p m t) := by
      rw [cell, sum_mul]
      exact sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [time_factorization]
      by_cases h : survival p m t = 0
      · rw [h, mul_zero, zero_mul]
        exact mul_nonneg (sum_nonneg fun x _ => by split <;> [exact (mass_pos p x).le; exact le_rfl]) (hv t)
      · rw [mul_assoc, mul_div_cancel₀ _ h]

namespace CriticalSource
variable (s : CriticalSource)

lemma shifted_record (t : Time n) (h : ℝ) :
    average (s.mask n) (fun m => prob (s.law n) (Record (s.law n) m t) *
      belowProb (s.law n) m t h) = s.prefixChance t.val * s.walk.survive (n-t.val) h := by
  obtain ⟨a,ha⟩ := t
  obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt_succ ha)
  subst n
  dsimp only
  rw [Nat.add_sub_cancel_left, ← peak_survival]
  change average (s.mask (a+b)) (fun m => prob _ (Record _ m ⟨a,ha⟩) *
    s.suffixChance ⟨a,ha⟩ h m) = _
  simp only [prefix_prob, suffixChance_split, prefixChance]
  exact s.mask_split a b (fun m => prob (s.law a) (Record (s.law a) m (Fin.last a)))
    (fun m => prob (s.law b) (fun x => peak (s.law b) m x ≤ h))

/-- A linear cost in barrier height, uniformly over all block lengths and all
first record times taken together. -/
theorem shifted_total : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
    ∑ t : Time n, s.prefixChance t.val * s.walk.survive (n-t.val) h ≤ C * (1+h) := by
  obtain ⟨A,hA,h₁⟩ := s.walk.reversedSign.all_horizons
  obtain ⟨B,hB,h₂⟩ := s.walk.half_line_succ
  refine ⟨4*(A*B), by positivity, fun n h hh => ?_⟩
  rw [mul_assoc 4]
  apply arcsine_sum_le _ _ _ (by positivity)
  intro i
  have hp : 0 ≤ s.prefixChance i.val := by
    unfold prefixChance average prob
    exact sum_nonneg fun m _ => mul_nonneg (s.mask_nonneg _ _)
      (sum_nonneg fun x _ => by split; exact (mass_pos _ _).le; exact le_rfl)
  have hleft := (mul_le_mul_of_nonneg_right (s.prefix_bound i.val) (sqrt_nonneg _)).trans (h₁ i.val)
  apply le_trans _ (mul_le_mul_of_nonneg_right hleft (show 0 ≤ B*(1+h) by positivity) |>.trans_eq (mul_assoc A B (1+h)).symm)
  apply le_trans _ (mul_le_mul_of_nonneg_left (h₂ (n-i.val) h hh) (mul_nonneg hp (sqrt_nonneg _)))
  exact le_of_eq (by ring)

def recordRatio (n : ℕ) (h : ℝ) (m : Mask n) (x : Bits n) :=
  let t := tau (s.law n) m x
  belowProb (s.law n) m t h / survival (s.law n) m t

theorem recordRatio_bound : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h : ℝ), 0 ≤ h →
    average (s.mask n) (fun m => expect (s.law n) (s.recordRatio n h m)) ≤ C*(1+h) := by
  obtain ⟨C,hC,hc⟩ := s.shifted_total
  refine ⟨C,hC,fun n h hh => ?_⟩
  apply le_trans _ (hc n h hh)
  simp_rw [← s.shifted_record]
  unfold average
  rw [sum_comm]
  refine sum_le_sum fun m _ => ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (s.mask_nonneg _ _)
  exact record_change _ _ (fun t => belowProb (s.law n) m t h) fun t =>
    sum_nonneg fun x _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl]

/-- The reciprocal survival cost also has an elementary bound; a cutoff of
order `(n+1)⁻¹` therefore costs only a constant under the actual record law. -/
theorem reciprocal_bound (n : ℕ) :
    average (s.mask n) (fun m => expect (s.law n) (fun x =>
      1 / survival (s.law n) m (tau (s.law n) m x))) ≤ (n:ℝ)+1 := by
  have h (m : Mask n) := (record_change (s.law n) m (fun _ => 1) (fun _ => zero_le_one)).trans
    (sum_le_sum (s := univ) fun t _ => mul_le_of_le_one_left zero_le_one (prob_le_one (s.law n) (Record (s.law n) m t)))
  refine (sum_le_sum (s := univ) fun m _ => mul_le_mul_of_nonneg_left (h m) (s.mask_nonneg n m)).trans_eq ?_
  rw [← sum_mul, mask_sum, one_mul]
  simp [Time]

end CriticalSource
end
end CriticalOverlap
