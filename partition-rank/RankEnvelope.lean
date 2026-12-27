module

public import RankCredits
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

@[expose] public section
noncomputable section
namespace Anchor
open Classical Real Finset

def leading (n : ℕ) (L : ℝ) := (L / (2*n)) ^ n

theorem amgm (k : ℕ) (a b x : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (eq : (k:ℝ) * a + b = (k+1:ℝ)*x) : b * a^k ≤ x^(k+1) := by
  by_cases zero : k = 0
  · simpa [zero] using eq.le
  rcases ha.eq_or_lt with e|pa
  · subst a; rw [zero_pow zero,mul_zero]; positivity
  rcases hb.eq_or_lt with e|pb
  · subst b; rw [zero_mul]; positivity
  have px : 0 < x := by
    by_contra! h; have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ (k+1:ℝ)) h
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ha]
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul pb.ne' (pow_pos pa _).ne',log_pow,log_pow,Nat.cast_succ]
  have u := log_le_sub_one_of_pos (div_pos pa px)
  have v := log_le_sub_one_of_pos (div_pos pb px)
  rw [log_div pa.ne' px.ne'] at u
  rw [log_div pb.ne' px.ne'] at v
  have e : (k:ℝ) * (a/x-1) + (b/x-1) = 0 := by
    field_simp; linarith
  linarith [mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α := ℝ) k)]

theorem maximize (k : ℕ) (t L : ℝ) (ht : 0 ≤ t) (le : t ≤ L) :
    t / 2 * leading k (L-t) ≤ leading (k+1) L := by
  by_cases e : k = 0
  · subst k; simpa [leading] using (div_le_div_of_nonneg_right le (by norm_num : (0:ℝ) ≤ 2))
  have h : 0 < (k:ℝ) := by positivity
  have hl := ht.trans le
  have hn := sub_nonneg.mpr le
  unfold leading
  rw [Nat.cast_succ]
  apply amgm _ _ _ _ (by positivity) (by positivity) (by positivity)
  field_simp; ring

variable {I : Type*}

/-- Summation over subsets is the binomial expression without grouping
terms of equal degree. -/
def envelope (s : Finset I) (L : ℝ) :=
  ∑ u ∈ s.powerset, (3:ℝ)^(s.card-u.card) * leading u.card L

theorem nonneg (s : Finset I) (L : ℝ) (h : 0 ≤ L) : 0 ≤ envelope s L := by
  unfold envelope leading; apply sum_nonneg; intros; positivity

theorem increasing (s : Finset I) {a b : ℝ} (ha : 0 ≤ a) (ab : a ≤ b) :
    envelope s a ≤ envelope s b := by
  apply sum_le_sum; intro u _
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_right ab (by positivity)) _) (by positivity)

theorem evolve (s : Finset I) (i : I) (hi : i ∉ s) {t L : ℝ} (ht : 0 ≤ t) (le : t ≤ L) :
    3 * envelope s L + t / 2 * envelope s (L-t) ≤ envelope (insert i s) L := by
  unfold envelope
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  apply add_le_add
  · apply sum_le_sum; intro u hu
    have sub := card_le_card (mem_powerset.mp hu)
    rw [card_insert_of_notMem hi,show s.card+1-u.card = s.card-u.card+1 by omega,pow_succ];
    exact le_of_eq (by ring)
  · apply sum_le_sum; intro u hu
    have ne : i ∉ u := fun h => hi (mem_powerset.mp hu h)
    rw [card_insert_of_notMem hi,card_insert_of_notMem ne,Nat.add_sub_add_right,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (maximize _ _ _ ht le) (by positivity)

/-- Explicit remainder uniform in `L`, with no hidden dependence on rank. -/
theorem asymptotic (s : Finset I) {L : ℝ} (hl : 0 ≤ L) :
    envelope s L ≤ leading s.card L + 6^s.card * (1+L)^(s.card-1) := by
  have hs : s ∈ s.powerset := mem_powerset.mpr Subset.rfl
  unfold envelope
  rw [← add_sum_erase _ _ hs,Nat.sub_self,pow_zero,one_mul]
  apply add_le_add le_rfl
  let b := (3:ℝ)^s.card * (1+L)^(s.card-1)
  calc
    _ ≤ ∑ _u ∈ s.powerset.erase s, b := by
      apply sum_le_sum; intro u hu
      obtain ⟨ne,h⟩ := mem_erase.mp hu
      have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h,ne⟩)
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)) _
        (by unfold leading; positivity) (by positivity)
      have e : L / (2*u.card) ≤ 1+L := by
        by_cases hc : u.card = 0
        · rw [hc]; simp; positivity
        have pos : 1 ≤ (u.card:ℝ) := by exact_mod_cast (show 1 ≤ u.card by omega)
        exact (div_le_self hl (by linarith : 1 ≤ (2:ℝ)*u.card)).trans (by linarith)
      exact (pow_le_pow_left₀ (by positivity) e u.card).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    _ ≤ (2:ℝ)^s.card * b := by
      rw [sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by unfold b; positivity)
      exact_mod_cast ((card_le_card (erase_subset s s.powerset)).trans_eq (card_powerset s))
    _ = _ := by unfold b; rw [← mul_assoc,← mul_pow]; norm_num

end Anchor
end
