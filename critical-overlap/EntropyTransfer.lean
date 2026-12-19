module
public import RecordLikelihood

@[expose] public section
namespace CriticalOverlap.CriticalSource
noncomputable section
open Finset Real
open scoped Classical

variable (s : CriticalSource) {n : ℕ}

def proxy (h H K : ℝ) (m : Mask n) (x : Bits n) :=
  K * belowProb (s.law n) m (tau (s.law n) m x) H + (n+1:ℝ)*exp (-h)

private lemma proxy_pos {K : ℝ} (h H : ℝ) (hK : 0 ≤ K) (m : Mask n) (x : Bits n) :
    0 < s.proxy h H K m x := by
  have hv : 0 ≤ belowProb (s.law n) m (tau (s.law n) m x) H :=
    sum_nonneg fun y _ => by split <;> [exact (mass_pos _ _).le; exact le_rfl]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hK hv) (by positivity)

private lemma proxy_ratio {K H : ℝ} (h : ℝ) (m : Mask n) (x : Bits n) :
    s.proxy h H K m x / survival (s.law n) m (tau (s.law n) m x) =
      K * s.recordRatio n H m x + ((n+1:ℝ)*exp (-h)) *
        (1 / survival (s.law n) m (tau (s.law n) m x)) := by
  simp only [proxy, recordRatio, add_div, mul_div_assoc, mul_one_div]

/-- The first-record likelihood gives a uniform normalization for the entropy
argument; the second summand handles paths outside the score cutoff. -/
theorem proxy_mean : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h H K : ℝ), 0 ≤ H → 0 ≤ K →
    average (s.mask n) (fun m => expect (s.law n) (fun x =>
      s.proxy h H K m x / survival (s.law n) m (tau (s.law n) m x))) ≤
      K * (C*(1+H)) + ((n+1:ℝ)*exp (-h)) * (n+1:ℝ) := by
  obtain ⟨C,hC,hc⟩ := s.recordRatio_bound
  refine ⟨C,hC,fun n h H K hH hK => ?_⟩
  have he := add_le_add (mul_le_mul_of_nonneg_left (hc n H hH) hK)
    (mul_le_mul_of_nonneg_left (s.reciprocal_bound n) (show 0 ≤ (n+1:ℝ)*exp (-h) by positivity))
  simp only [average, expect, proxy_ratio, mul_add, sum_add_distrib] at he ⊢
  simp_rw [mul_left_comm (mass _ _) K, mul_left_comm (mass _ _) ((n+1:ℝ)*exp (-h)),
    ← mul_sum, mul_left_comm (s.mask n _) K, mul_left_comm (s.mask n _) ((n+1:ℝ)*exp (-h)),
    ← mul_sum]
  exact he

/-- If all near maxima lie in the chosen time window except on a bad event,
the entropy excess pays only its probability times the cutoff, not its
conditional log-survival cost. -/
theorem entropy_transfer : ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (h H K : ℝ), 0 ≤ H → 0 ≤ K →
    ∀ err : Mask n → Bits n → ℝ,
    (∀ m x, orderedBound (s.law n) m x ≤ peak (s.law n) m x + log (s.proxy h H K m x) + err m x) →
    bestKL (s.law n) (s.mask n) - correctedPeak (s.law n) (s.mask n) ≤
      1 + log (K * (C*(1+H)) + ((n+1:ℝ)*exp (-h)) * (n+1:ℝ)) +
        average (s.mask n) (fun m => expect (s.law n) (err m)) := by
  obtain ⟨C,hC,hc⟩ := s.proxy_mean
  refine ⟨C,hC,fun n h H K hH hK err hlo => ?_⟩
  let B := K * (C*(1+H)) + ((n+1:ℝ)*exp (-h)) * (n+1:ℝ)
  have hB : 0 < B := by unfold B; positivity
  let q := fun (m : Mask n) (x : Bits n) => survival (s.law n) m (tau (s.law n) m x)
  let r := fun m x => s.proxy h H K m x / q m x
  have ht (m : Mask n) (x : Bits n) : orderedBound (s.law n) m x ≤
      peak (s.law n) m x + log (q m x) + log B + err m x + (r m x * B⁻¹ - 1) := by
    have hp := s.proxy_pos h H hK m x
    have hq : 0 < q m x := survival_pos _ _ _
    have hlog := log_le_sub_one_of_pos (div_pos (div_pos hp hq) hB)
    rw [log_div (div_pos hp hq).ne' hB.ne', log_div hp.ne' hq.ne', div_eq_mul_inv _ B] at hlog
    unfold r
    linarith only [hlog, hlo m x]
  have hv := sum_le_sum (s := univ) fun m _ => mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun x _ => mul_le_mul_of_nonneg_left (ht m x) (mass_pos (s.law n) x).le)
      (s.mask_nonneg n m)
  have hr : average (s.mask n) (fun m => expect (s.law n) (r m)) * B⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hB]
    exact hc n h H K hH hK
  have hu := ordered_entropy (s.law n) (s.mask n) (s.mask_nonneg n) (s.mask_sum n)
  change _ ≤ 1 + log B + _
  simp only [correctedPeak, average, expect, mul_add, mul_sub, mul_one, sum_add_distrib,
    sum_sub_distrib, ← mul_assoc, ← sum_mul, mass_sum, mask_sum, one_mul] at hv hr hu ⊢
  unfold q at hv
  linarith only [hv, hr, hu]

end
end CriticalOverlap.CriticalSource
