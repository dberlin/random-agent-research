module

public import TensorOptimum

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Finset Real Filter

abbrev Classes {G : ℕ} (g : Fin G) := Fin (2^g.val)

def caps {G : ℕ} (g : Fin G) := 2^g.val

def population (G : ℕ) := Fintype.card (Σ g : Fin G, Classes g)

lemma count (G : ℕ) : population G + 1 = 2^G := by
  rw [population,Fintype.card_sigma]
  simp only [Classes,Fintype.card_fin,Fin.sum_univ_eq_sum_range (fun i => (2:ℕ)^i)]
  induction G with
  | zero => simp
  | succ G ih => rw [sum_range_succ,pow_succ]; omega

lemma exact_envelope (G : ℕ) : envelope (@caps G) = 1+G := by
  have e (g : Fin G) : WeightedRounding.decay g.val * (caps g:ℝ) = 1 := by
    rw [WeightedRounding.decay,caps,Nat.cast_pow,Nat.cast_ofNat,← mul_pow]
    norm_num
  rw [envelope]
  simp_rw [e]
  simp

private lemma log_bounds (G : ℕ) :
    (G:ℝ)/2 ≤ log (4+population G) ∧ log (4+population G) ≤ 2+G := by
  have e : (population G : ℝ)+1 = 2^G := by exact_mod_cast count G
  have h : 1 ≤ (2:ℝ)^G := one_le_pow₀ (by norm_num)
  have up : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]
  have lo : 1/2 ≤ log 2 := by
    have p := log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [log_inv] at p
    linarith
  constructor
  · refine le_trans ?_ (log_le_log (by positivity : (0:ℝ) < 2^G)
      (show (2:ℝ)^G ≤ 4+population G by linarith))
    rw [log_pow]
    linarith only [mul_le_mul_of_nonneg_left lo (Nat.cast_nonneg G)]
  · have q : 4+(population G:ℝ) ≤ 2^(G+2) := by rw [pow_add]; linarith only [h,e]
    refine (log_le_log (by positivity) q).trans ?_
    rw [log_pow,Nat.cast_add,Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left up (by positivity : 0 ≤ (G:ℝ)+2)]

/-- Both parameters in the dyadic example, for the actual finite sum
    of the class cardinalities, with no floor-log dimension substitution. -/
theorem compare : ∀ᶠ G : ℕ in atTop,
    56 ≤ log (2*envelope (@caps G)) ∧
    log (log (4+population G)) ≤ log (2+G) ∧
    log (2+(G:ℝ)) ≤ log (2*envelope (@caps G)) ∧
    log (2*envelope (@caps G)) ≤ 2*log (log (4+population G)) := by
  have h := (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop 56)
  filter_upwards [h,eventually_ge_atTop 1] with G hG ge
  have g : (1:ℝ) ≤ G := by exact_mod_cast ge
  have p : (0:ℝ) < G := zero_lt_one.trans_le g
  obtain ⟨lo,hi⟩ := log_bounds G
  have q := lt_of_lt_of_le (half_pos p) lo
  rw [exact_envelope]
  have big : 56 ≤ log (2*(1+(G:ℝ))) := le_trans hG (log_le_log p (by linarith))
  refine ⟨big,log_le_log q hi,log_le_log (by positivity) (by linarith),?_⟩
  have a := log_le_log (by positivity : 0 < 2*(1+(G:ℝ)))
    (show 2*(1+(G:ℝ)) ≤ 8*log (4+population G) by linarith only [g,lo])
  rw [log_mul (by norm_num) q.ne'] at a
  linarith only [a,big,log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

end PartialComposition.TensorUpper
