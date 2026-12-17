import SpanModel

noncomputable section
namespace Discovery
open GrowingBudget Real Finset Filter
open scoped Classical
variable {m n N : ℕ} {α γ δ : ℝ}

/-- The density loss pays both for discarding exceptional anchors and for
fixing the entire tuple of cut nodes, but never for fixing path lengths. -/
def rate (K α γ : ℝ) : ℝ := min (γ/2) (α / (4 * tower K))

theorem rate_pos {K : ℝ} (_hk : 1 ≤ K) (ha : 0 < α) (hg : 0 < γ) : 0 < rate K α γ := by
  have ht : 0 < tower K := exp_pos _
  unfold rate
  positivity

private theorem after_exception (D E : Finset (Input m))
    (hδ : 2*δ ≤ γ) (hm : 1 ≤ δ*m)
    (hd : (2:ℝ)^((1-δ)*m) < D.card)
    (he : (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(γ*m*log 2))) :
    (2:ℝ)^((1-δ)*m) < 2 * ((D \ E).card:ℝ) := by
  have small : (2:ℝ) * E.card ≤ (2:ℝ)^((1-δ)*m) := by
    apply le_trans (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_pow,log_exp,log_rpow (by norm_num : (0:ℝ) < 2)]
    have h := mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg (α := ℝ) m)
    linarith only [mul_le_mul_of_nonneg_right (show 1 + δ*m ≤ γ*m by linarith)
      (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
  have hd' : (D.card:ℝ) ≤ (D \ E).card + (E.card:ℝ) := by
    exact_mod_cast (show D.card ≤ (D \ E).card + E.card by
      have := card_sdiff_add_card_inter D E
      have hde : (D ∩ E).card ≤ E.card := card_le_card inter_subset_right
      omega)
  linarith

/-- The cost of a dense exterior-and-node fibre in the prescribed coordinates. -/
theorem fiber_bound {K : ℝ} (hk : 1 ≤ K) {D E : Finset (Input m)} {H : Finset (Input n)}
    (hn : n ≤ m) (ha : α*m ≤ n) (hN : 0 < N) (hs : (N:ℝ) ≤ (2:ℝ)^(δ*m))
    (hδ : δ = rate K α γ) (hm : 1 ≤ δ*m)
    (hd : (2:ℝ)^((1-δ)*m) < D.card)
    (he : (E.card:ℝ) ≤ (2:ℝ)^m * exp (-(γ*m*log 2)))
    (hc : (D \ E).card ≤ 2^(m-n) * N^(segments K + 1) * H.card) :
    H.Nonempty ∧ log ((2:ℝ)^n / H.card) ≤ log (K*n+1) +
      ((segments K:ℝ)+1) * ((n:ℝ) / tower K * log 2) := by
  have ht : 0 < tower K := exp_pos _
  have hδ₁ : 2*δ ≤ γ := by linarith [show δ ≤ γ/2 by rw [hδ]; exact min_le_left _ _]
  have hδ₂ : 4*δ*m ≤ (n:ℝ) / tower K := by
    have h : δ ≤ α / (4 * tower K) := by rw [hδ]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h
    rw [le_div_iff₀ ht]
    linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) m)]
  have hlarge := after_exception D E hδ₁ hm hd he
  have upper : (2:ℝ)^((1-δ)*m) < 2 * ((2:ℝ)^(m-n) * (N:ℝ)^(segments K + 1) * H.card) :=
    hlarge.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by norm_num))
  have hH : 0 < H.card := by
    by_contra! hz
    rw [show H.card = 0 by omega, Nat.cast_zero,mul_zero,mul_zero] at upper
    exact (not_lt_of_ge (by positivity)) upper
  have hl := Real.log_lt_log (by positivity) upper
  have hb := Real.log_le_log (by positivity) hs
  rw [log_rpow (by norm_num : (0:ℝ) < 2)] at hb
  rw [log_rpow (by norm_num : (0:ℝ) < 2),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub hn,Nat.cast_add,Nat.cast_one] at hl
  refine ⟨card_pos.mp hH,?_⟩
  rw [log_div (by positivity) (by positivity),log_pow]
  have l : 0 < log 2 := by positivity
  have b : 1 + δ*m + ((segments K:ℝ)+1)*(δ*m) ≤
      ((segments K:ℝ)+1) * ((n:ℝ) / tower K) := by
    have hh : 0 ≤ (segments K:ℝ) := Nat.cast_nonneg _
    linarith only [hm,hδ₂,mul_le_mul_of_nonneg_left hδ₂ hh,
      mul_le_mul_of_nonneg_left hm hh,hh]
  linarith only [hl,mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (segments K:ℝ)+1 by positivity),mul_le_mul_of_nonneg_right b l.le,
    log_nonneg (le_add_of_nonneg_left (mul_nonneg (zero_le_one.trans hk)
      (Nat.cast_nonneg n)) : 1 ≤ K*n+1)]

/-- Every sufficiently dense slice of the cut inputs yields cells at one
scale. This statement uses the unconditional entropy theorem. -/
theorem dense_cells {K : ℝ} (hk : 1 ≤ K) {n : ℕ} (hn : tower K < n)
    (L : Lists n (segments K) (width K n)) (hne : L.domain.Nonempty)
    (hd : log ((2:ℝ)^n / L.domain.card) ≤ log (K*n+1) +
      ((segments K:ℝ)+1) * ((n:ℝ) / tower K * log 2)) :
    ∃ s : Scale, InRange K s ∧ Nonempty (Cells L s ∅) := by
  obtain ⟨s,hs,h⟩ := list_of_restriction hk
    (restriction_of_entropy (entropy_estimate hk hn)) L hne hd
  exact ⟨s,hs,h ∅ (by rw [card_empty,Nat.cast_zero]; positivity)⟩

#print axioms rate_pos
#print axioms fiber_bound
#print axioms dense_cells
end Discovery
