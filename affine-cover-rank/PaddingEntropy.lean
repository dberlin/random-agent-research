import Padding

/-!
# Proposition 2(d): the spectral entropy of a sign of small density

`small_density_entropy`: a sign `g` that equals `-1` on a fraction `μ ≤ 1/8` of the cube has
spectral entropy at most `h(4μ) + 4μ log₂ sp(g)`, `h` the binary entropy in bits (`h2`).
`pad_entropy` is the case of the padded label with `b ≥ 3`.
-/

namespace AffineCoverRank.Padding

open Finset Real

noncomputable section

variable {d : ℕ}

/-- Binary entropy in bits. -/
def h2 (x : ℝ) : ℝ := x * logb 2 (1 / x) + (1 - x) * logb 2 (1 / (1 - x))

lemma h2_le_one {x : ℝ} : h2 x ≤ 1 := by
  have e : h2 x = binEntropy x / Real.log 2 := by
    unfold h2 binEntropy logb
    rw [one_div, one_div]; ring
  rw [e, div_le_one (Real.log_pos one_lt_two)]
  exact binEntropy_le_log_two

lemma walsh_zero_sign (g : Cube d → ℝ) (sign : ∀ x, g x = 1 ∨ g x = -1) :
    walsh g 0 = 2 ^ d - 2 * (minus g).card := by
  have e : ∀ x, g x * chi 0 x = 1 - 2 * (if g x = -1 then (1 : ℝ) else 0) := by
    intro x
    rw [chi_zero_left, mul_one]
    rcases sign x with h | h <;> simp [h] <;> norm_num
  unfold walsh
  simp only [e, sum_sub_distrib, ← mul_sum, sum_boole, sum_const, card_univ, nsmul_eq_mul,
    mul_one, card_cube, minus]

lemma walsh_total_sign (g : Cube d → ℝ) (sign : ∀ x, g x = 1 ∨ g x = -1) :
    ∑ u, walsh g u ^ 2 = ((2 : ℝ) ^ d) ^ 2 := by
  have e (x) : g x ^ 2 = 1 := by rcases sign x with h | h <;> simp [h]
  rw [parseval_walsh]
  simp only [e, sum_const, card_univ, nsmul_eq_mul, card_cube, mul_one, sq]

/-- **Proposition 2(d), entropy (general form).** A sign of density `μ ≤ 1/8` of the value
`-1` has spectral entropy at most `h(4μ) + 4μ log₂ sp`. -/
theorem small_density_entropy (g : Cube d → ℝ) (sign : ∀ x, g x = 1 ∨ g x = -1)
    (small : ((minus g).card : ℝ) / 2 ^ d ≤ 1 / 8) :
    spectralEntropy g ≤ h2 (4 * (((minus g).card : ℝ) / 2 ^ d)) +
      4 * (((minus g).card : ℝ) / 2 ^ d) * logb 2 (sp g) := by
  classical
  have N : (0 : ℝ) < 2 ^ d := by positivity
  set μ : ℝ := ((minus g).card : ℝ) / 2 ^ d with hμ
  have μ0 : 0 ≤ μ := by positivity
  set p := spectralLaw g with hp
  have pnn (u) : 0 ≤ p u := by
    rw [hp, spectralLaw]; exact div_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have psum : ∑ u, p u = 1 := by
    simp only [hp, spectralLaw]
    rw [← sum_div, walsh_total_sign g sign]
    exact div_self (by positivity)
  have p0 : p 0 = (1 - 2 * μ) ^ 2 := by
    rw [hp, spectralLaw, walsh_total_sign g sign, walsh_zero_sign g sign, ← div_pow, hμ]
    congr 1
    field_simp
  let I := wsupp g
  have outside (u) (hu : u ∉ I) : p u = 0 := by
    have zero : walsh g u = 0 := by simpa [I, wsupp] using hu
    simp [hp, spectralLaw, zero]
  have ent : spectralEntropy g = ∑ u ∈ I, p u * logb 2 (1 / p u) := by
    unfold spectralEntropy
    exact (sum_subset (subset_univ I) (fun u _ hu => by
      change p u * logb 2 (1 / p u) = 0; rw [outside u hu, zero_mul])).symm
  rcases μ0.eq_or_lt with z | pos
  · -- the constant sign
    rw [← z] at p0 ⊢
    have p0' : p 0 = 1 := by rw [p0]; norm_num
    have rest (u) (hu : u ≠ 0) : p u = 0 := by
      have le : p u + p 0 ≤ ∑ v, p v := by
        rw [← sum_pair hu]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => pnn v)
      linarith [pnn u]
    have zero : spectralEntropy g = 0 := by
      unfold spectralEntropy
      refine sum_eq_zero fun u _ => ?_
      change p u * logb 2 (1 / p u) = 0
      by_cases hu : u = 0
      · rw [hu, p0']; simp
      · rw [rest u hu, zero_mul]
    rw [zero]
    simp [h2]
  · set x := 4 * μ with hx
    have x0 : 0 < x := by positivity
    have x1 : x ≤ 1 / 2 := by rw [hx]; linarith
    have mdef : 1 - p 0 = 4 * μ * (1 - μ) := by rw [p0]; ring
    have mpos : 0 < 1 - p 0 := by rw [mdef]; exact mul_pos x0 (by linarith)
    have mle : 1 - p 0 ≤ x := by rw [mdef, hx]; nlinarith
    have h0 : (0 : Cube d) ∈ I := by
      by_contra hn
      have := outside 0 hn
      rw [p0] at this
      nlinarith
    have isum : ∑ u ∈ I, p u = 1 := by
      rw [sum_subset (subset_univ I) (fun u _ hu => outside u hu)]; exact psum
    have jsum : ∑ u ∈ I.erase 0, p u = 1 - p 0 := by
      rw [← add_sum_erase I p h0] at isum; linarith
    have jne : (I.erase 0).Nonempty := by
      by_contra hn
      rw [not_nonempty_iff_eq_empty] at hn
      rw [hn, sum_empty] at jsum
      linarith
    set c : ℝ := ((I.erase 0).card : ℝ) with hc
    have c1 : 1 ≤ c := by rw [hc]; exact_mod_cast jne.card_pos
    have ck : c ≤ sp g := by
      rw [hc]; exact_mod_cast card_le_card (erase_subset 0 I)
    let q : Cube d → ℝ := fun u => if u = 0 then 1 - x else x / c
    have qpos (u) (_ : u ∈ I) : 0 < q u := by
      unfold q; split
      · linarith
      · positivity
    have qsum : ∑ u ∈ I, q u ≤ 1 := by
      rw [← add_sum_erase I q h0]
      have e : ∑ u ∈ I.erase 0, q u = x := by
        rw [sum_congr rfl (fun u hu => by
          simp only [q, (mem_erase.mp hu).1, ite_false] : ∀ u ∈ I.erase 0, q u = x / c)]
        rw [sum_const, nsmul_eq_mul, ← hc]
        field_simp
      rw [e]; simp [q]
    have gb := gibbs I p q (fun u _ => pnn u) qpos isum qsum
    set A := logb 2 (1 / (1 - x)) with hA
    set B := logb 2 (1 / x) with hB
    have A0 : 0 ≤ A := logb_nonneg one_lt_two (by
      rw [le_div_iff₀ (by linarith)]; linarith)
    have A1 : A ≤ 1 := by
      have := logb_le_logb_of_le (b := 2) one_lt_two (div_pos one_pos (by linarith) : (0 : ℝ) < 1 / (1 - x))
        (show 1 / (1 - x) ≤ 2 by rw [div_le_iff₀ (by linarith)]; linarith)
      rwa [logb_self_eq_one one_lt_two] at this
    have B1 : 1 ≤ B := by
      have := logb_le_logb_of_le (b := 2) one_lt_two (by norm_num : (0 : ℝ) < 2)
        (show 2 ≤ 1 / x by rw [le_div_iff₀ x0]; linarith)
      rwa [logb_self_eq_one one_lt_two] at this
    have lc0 : 0 ≤ logb 2 c := logb_nonneg one_lt_two c1
    have lck : logb 2 c ≤ logb 2 (sp g) :=
      logb_le_logb_of_le one_lt_two (by linarith) ck
    have rhs : ∑ u ∈ I, p u * logb 2 (1 / q u) = p 0 * A + (1 - p 0) * (B + logb 2 c) := by
      rw [← add_sum_erase I _ h0]
      congr 1
      · simp [q, hA]
      · rw [← jsum, sum_mul]
        refine sum_congr rfl fun u hu => ?_
        simp only [q, (mem_erase.mp hu).1, ite_false]
        rw [one_div_div, logb_div (by linarith) x0.ne', hB, one_div, logb_inv]
        ring
    rw [ent]
    refine gb.trans ?_
    rw [rhs, h2]
    nlinarith [mul_nonneg (sub_nonneg.mpr mle) (sub_nonneg.mpr (A1.trans B1)),
      mul_le_mul mle lck lc0 x0.le, pnn 0]

/-- **Proposition 2(d), entropy.** If `b ≥ 3`, then `H(p') ≤ h(4μ) + 4μ log₂ k'` with
`μ = |{f = -1}| / (2^b N)`. -/
theorem pad_entropy {n : ℕ} (b : ℕ) (hb : 3 ≤ b) (f : Cube n → ℝ) :
    spectralEntropy (padLabel b f) ≤ h2 (4 * (((minus f).card : ℝ) / (2 ^ b * 2 ^ n))) +
      4 * (((minus f).card : ℝ) / (2 ^ b * 2 ^ n)) * logb 2 (sp (padLabel b f)) := by
  obtain ⟨e, le⟩ := pad_density b f
  rw [← e]
  apply small_density_entropy _ (padLabel_sign b f)
  refine le.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
  calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hb

end

end AffineCoverRank.Padding
