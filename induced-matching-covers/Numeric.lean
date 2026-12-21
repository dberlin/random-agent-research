import Mathlib

/-!
# Numerical facts

* `four_log_two_mul_le_binEntropy`: `4 log 2 · q (1 - q) ≤ h(q)` on `[0, 1]`, where `h` is the
  binary entropy in nats (`Real.binEntropy`); in bits this is `4 q (1 - q) ≤ H₂(q)`.
* `Hn a b = (a + b) log (a + b) - a log a - b log b` and its lower bound
  `4 log 2 · a b ≤ (a + b) · Hn a b` (`four_log_two_mul_le_Hn`).
* `pot C n = n log n / (4 log 2) + C n = n log₂ n / 4 + C n`, the splitting identity `pot_add`
  and superadditivity `sum_pot_le`.
* `node_ineq`: the four-count inequality behind the matching bound at a node.
* `card_offsets_ge`: at most one of the eight offsets separates two consecutive integers.
-/

namespace InducedMatchingCovers

open Real Finset

/-! ## The entropy inequality -/

/-- `gapF q = h(q) - 4 log 2 · q (1 - q)`. -/
noncomputable def gapF (q : ℝ) : ℝ := binEntropy q - 4 * log 2 * (q * (1 - q))

/-- The derivative of `gapF` on `(0, 1)`. -/
noncomputable def gapG (q : ℝ) : ℝ := log (1 - q) - log q - 4 * log 2 * (1 - 2 * q)

/-- The derivative of `gapG` on `(0, 1)`. -/
noncomputable def gapG' (q : ℝ) : ℝ := 8 * log 2 - 1 / (q * (1 - q))

lemma hasDerivAt_gapF {q : ℝ} (h0 : q ≠ 0) (h1 : q ≠ 1) : HasDerivAt gapF (gapG q) q := by
  have h2 : HasDerivAt (fun x : ℝ => 4 * log 2 * (x * (1 - x)))
      (4 * log 2 * (1 * (1 - q) + q * (0 - 1))) q :=
    ((hasDerivAt_id' q).mul ((hasDerivAt_const q (1 : ℝ)).sub (hasDerivAt_id' q))).const_mul _
  have h := (hasDerivAt_binEntropy h0 h1).sub h2
  exact h.congr_deriv (by unfold gapG; ring)

lemma hasDerivAt_gapG {q : ℝ} (h0 : 0 < q) (h1 : q < 1) : HasDerivAt gapG (gapG' q) q := by
  have hA : HasDerivAt (fun x : ℝ => log (1 - x)) (-1 / (1 - q)) q :=
    ((hasDerivAt_id' q).const_sub (1 : ℝ)).log (by show (1 : ℝ) - q ≠ 0; linarith)
  have hB : HasDerivAt (fun x : ℝ => log x) q⁻¹ q := hasDerivAt_log (ne_of_gt h0)
  have hC : HasDerivAt (fun x : ℝ => 4 * log 2 * (1 - 2 * x)) (4 * log 2 * (0 - 2 * 1)) q :=
    ((hasDerivAt_const q (1 : ℝ)).sub ((hasDerivAt_id' q).const_mul 2)).const_mul _
  have h := (hA.sub hB).sub hC
  refine h.congr_deriv ?_
  unfold gapG'
  have h1' : (1 - q) ≠ 0 := by linarith
  have h0' : q ≠ 0 := ne_of_gt h0
  field_simp
  ring

lemma continuous_gapF : Continuous gapF := by
  unfold gapF
  exact binEntropy_continuous.sub (by fun_prop)

lemma gapF_zero : gapF 0 = 0 := by simp [gapF]

lemma gapF_half : gapF 2⁻¹ = 0 := by
  unfold gapF
  rw [binEntropy_two_inv]
  ring

lemma gapG_half : gapG 2⁻¹ = 0 := by
  unfold gapG
  norm_num

lemma gapF_one_sub (q : ℝ) : gapF (1 - q) = gapF q := by
  unfold gapF
  rw [binEntropy_one_sub]
  ring

lemma gapG'_lt {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d ≤ 2⁻¹) : gapG' c < gapG' d := by
  unfold gapG'
  have h1 : 0 < c * (1 - c) := by nlinarith
  have h2 : c * (1 - c) < d * (1 - d) := by nlinarith
  have : 1 / (d * (1 - d)) < 1 / (c * (1 - c)) := one_div_lt_one_div_of_lt h1 h2
  linarith

lemma continuousOn_gapG {a b : ℝ} (ha : 0 < a) (hb : b < 1) : ContinuousOn gapG (Set.Icc a b) :=
  fun x hx => (hasDerivAt_gapG (by linarith [hx.1]) (by linarith [hx.2])).continuousAt.continuousWithinAt

lemma gapF_nonneg_of_le_half {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 2⁻¹) : 0 ≤ gapF q := by
  by_contra hneg'
  have hneg : gapF q < 0 := lt_of_not_ge hneg'
  have hq0 : 0 < q := by
    rcases h0.lt_or_eq with h | h
    · exact h
    · subst h; rw [gapF_zero] at hneg; exact absurd hneg (lt_irrefl 0)
  have hq1 : q < 2⁻¹ := by
    rcases h1.lt_or_eq with h | h
    · exact h
    · subst h; rw [gapF_half] at hneg; exact absurd hneg (lt_irrefl 0)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 2⁻¹, HasDerivAt gapF (gapG x) x := fun x hx =>
    hasDerivAt_gapF (ne_of_gt hx.1) (by linarith [hx.2])
  -- first mean value step on `[0, q]`
  obtain ⟨a, ha, hga⟩ := exists_hasDerivAt_eq_slope gapF gapG hq0
    continuous_gapF.continuousOn (fun x hx => hderiv x ⟨hx.1, by linarith [hx.2]⟩)
  -- second on `[q, 1/2]`
  obtain ⟨b, hb, hgb⟩ := exists_hasDerivAt_eq_slope gapF gapG hq1
    continuous_gapF.continuousOn (fun x hx => hderiv x ⟨by linarith [hx.1], hx.2⟩)
  rw [gapF_zero] at hga
  rw [gapF_half] at hgb
  have hGa : gapG a < 0 := by
    rw [hga]; exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  have hGb : 0 < gapG b := by
    rw [hgb]; exact div_pos (by linarith) (by linarith)
  have hab : a < b := by linarith [ha.2, hb.1]
  have hb1 : b < 2⁻¹ := hb.2
  have ha0 : 0 < a := ha.1
  obtain ⟨c, hc, hgc⟩ := exists_hasDerivAt_eq_slope gapG gapG' hab
    (continuousOn_gapG ha0 (by linarith))
    (fun x hx => hasDerivAt_gapG (by linarith [hx.1]) (by linarith [hx.2]))
  obtain ⟨d, hd, hgd⟩ := exists_hasDerivAt_eq_slope gapG gapG' hb1
    (continuousOn_gapG (by linarith) (by norm_num))
    (fun x hx => hasDerivAt_gapG (by linarith [hx.1]) (by linarith [hx.2]))
  rw [gapG_half] at hgd
  have hc' : 0 < gapG' c := by
    rw [hgc]; exact div_pos (by linarith) (by linarith)
  have hd' : gapG' d < 0 := by
    rw [hgd]; exact div_neg_of_neg_of_pos (by linarith) (by linarith [hd.1, hd.2])
  have hcd : gapG' c < gapG' d := gapG'_lt (by linarith [hc.1]) (by linarith [hc.2, hd.1]) hd.2.le
  linarith

lemma gapF_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : 0 ≤ gapF q := by
  rcases le_total q 2⁻¹ with h | h
  · exact gapF_nonneg_of_le_half h0 h
  · rw [← gapF_one_sub]
    exact gapF_nonneg_of_le_half (by linarith) (by linarith)

/-- `4 log 2 · q (1 - q) ≤ h(q)` for `0 ≤ q ≤ 1` (natural logarithms); in bits,
`4 q (1 - q) ≤ H₂(q)`. -/
theorem four_log_two_mul_le_binEntropy {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    4 * log 2 * (q * (1 - q)) ≤ binEntropy q := by
  have := gapF_nonneg h0 h1
  unfold gapF at this
  linarith

/-! ## Entropy of a split of a finite set -/

/-- `Hn a b = (a + b) log (a + b) - a log a - b log b`, which is `(a + b)` times the binary
entropy (in nats) of the split of `a + b` points into parts of sizes `a` and `b`. -/
noncomputable def Hn (a b : ℕ) : ℝ :=
  ((a : ℝ) + b) * log ((a : ℝ) + b) - (a : ℝ) * log a - (b : ℝ) * log b

lemma mul_log_div (a N : ℝ) (hN : 0 < N) : a * log (a / N) = a * log a - a * log N := by
  rcases eq_or_ne a 0 with h | h
  · subst h; simp
  · rw [log_div h (ne_of_gt hN)]; ring

lemma Hn_eq (a b : ℕ) (hN : 0 < (a : ℝ) + b) :
    Hn a b = ((a : ℝ) + b) * binEntropy ((a : ℝ) / ((a : ℝ) + b)) := by
  set N : ℝ := (a : ℝ) + b with hNdef
  have h1q : 1 - (a : ℝ) / N = (b : ℝ) / N := by
    field_simp; rw [hNdef]; ring
  unfold binEntropy
  rw [h1q, log_inv, log_inv]
  have e1 := mul_log_div (a : ℝ) N hN
  have e2 := mul_log_div (b : ℝ) N hN
  have : (a : ℝ) / N * -log ((a : ℝ) / N) + (b : ℝ) / N * -log ((b : ℝ) / N)
      = -((a : ℝ) * log ((a : ℝ) / N) + (b : ℝ) * log ((b : ℝ) / N)) / N := by
    field_simp
    ring
  rw [this, e1, e2]
  unfold Hn
  rw [← hNdef]
  field_simp
  ring

/-- `4 log 2 · a b ≤ (a + b) · Hn a b`. -/
theorem four_log_two_mul_le_Hn (a b : ℕ) :
    4 * log 2 * ((a : ℝ) * b) ≤ ((a : ℝ) + b) * Hn a b := by
  rcases Nat.eq_zero_or_pos (a + b) with h | h
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; simp [Hn]
  · have hN : 0 < (a : ℝ) + b := by exact_mod_cast h
    rw [Hn_eq a b hN]
    set N : ℝ := (a : ℝ) + b
    have hq0 : 0 ≤ (a : ℝ) / N := div_nonneg (by positivity) hN.le
    have hq1 : (a : ℝ) / N ≤ 1 := by
      rw [div_le_one hN]; simp [N]
    have key := four_log_two_mul_le_binEntropy hq0 hq1
    have h1q : 1 - (a : ℝ) / N = (b : ℝ) / N := by
      field_simp; simp [N]
    rw [h1q] at key
    have hNN : 0 < N * N := by positivity
    have : 4 * log 2 * ((a : ℝ) * b) = N * N * (4 * log 2 * ((a : ℝ) / N * ((b : ℝ) / N))) := by
      field_simp
    rw [this]
    calc N * N * (4 * log 2 * ((a : ℝ) / N * ((b : ℝ) / N)))
        ≤ N * N * binEntropy ((a : ℝ) / N) := by
          exact mul_le_mul_of_nonneg_left key hNN.le
      _ = N * (N * binEntropy ((a : ℝ) / N)) := by ring
      _ ≤ N * (N * binEntropy ((a : ℝ) / N)) := le_refl _

lemma Hn_nonneg (a b : ℕ) : 0 ≤ Hn a b := by
  unfold Hn
  have ha : (a : ℝ) * log a ≤ (a : ℝ) * log ((a : ℝ) + b) := by
    rcases Nat.eq_zero_or_pos a with h | h
    · subst h; simp
    · have : (0 : ℝ) < a := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left (log_le_log this (by simp)) this.le
  have hb : (b : ℝ) * log b ≤ (b : ℝ) * log ((a : ℝ) + b) := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp
    · have : (0 : ℝ) < b := by exact_mod_cast h
      exact mul_le_mul_of_nonneg_left (log_le_log this (by simp)) this.le
  nlinarith

lemma Hn_zero_left (b : ℕ) : Hn 0 b = 0 := by simp [Hn]

lemma Hn_zero_right (a : ℕ) : Hn a 0 = 0 := by simp [Hn]

/-! ## The potential `n log₂ n / 4 + C n` -/

/-- `pot C n = n log n / (4 log 2) + C n`, that is `n log₂ n / 4 + C n`. -/
noncomputable def pot (C : ℝ) (n : ℕ) : ℝ := (n : ℝ) * log n / (4 * log 2) + C * n

lemma pot_add (C : ℝ) (a b : ℕ) : pot C (a + b) = pot C a + pot C b + Hn a b / (4 * log 2) := by
  unfold pot Hn
  push_cast
  ring

lemma pot_nonneg {C : ℝ} (hC : 0 ≤ C) (n : ℕ) : 0 ≤ pot C n := by
  unfold pot
  have : 0 ≤ (n : ℝ) * log n := mul_nonneg (by positivity) (log_natCast_nonneg n)
  have h2 : 0 < 4 * log 2 := by have := log_pos (by norm_num : (1 : ℝ) < 2); linarith
  positivity

lemma pot_mono_C {C D : ℝ} (h : C ≤ D) (n : ℕ) : pot C n ≤ pot D n := by
  unfold pot
  have : C * n ≤ D * n := mul_le_mul_of_nonneg_right h (by positivity)
  linarith

/-- Superadditivity of `pot C` over a finite family. -/
theorem sum_pot_le {ι : Type*} (s : Finset ι) (n : ι → ℕ) (C : ℝ) :
    ∑ i ∈ s, pot C (n i) ≤ pot C (∑ i ∈ s, n i) := by
  unfold pot
  set N := ∑ i ∈ s, n i
  have h2 : 0 < 4 * log 2 := by have := log_pos (by norm_num : (1 : ℝ) < 2); linarith
  have hle : ∀ i ∈ s, (n i : ℝ) * log (n i) ≤ (n i : ℝ) * log N := by
    intro i hi
    rcases Nat.eq_zero_or_pos (n i) with h | h
    · simp [h]
    · have hp : (0 : ℝ) < n i := by exact_mod_cast h
      have hNi : n i ≤ N := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
      exact mul_le_mul_of_nonneg_left (log_le_log hp (by exact_mod_cast hNi)) hp.le
  have hsum : ∑ i ∈ s, (n i : ℝ) * log (n i) ≤ (N : ℝ) * log N := by
    calc ∑ i ∈ s, (n i : ℝ) * log (n i) ≤ ∑ i ∈ s, (n i : ℝ) * log N := Finset.sum_le_sum hle
      _ = (N : ℝ) * log N := by rw [← Finset.sum_mul]; simp [N]
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have : (∑ i ∈ s, (n i : ℝ)) = (N : ℝ) := by simp [N]
  rw [this]
  have := div_le_div_of_nonneg_right hsum h2.le
  linarith

/-! ## The node inequality -/

/-- With `l1, l0` the left vertices with bit `1, 0`, `r1, r0` the right ones, `N` the total,
`A = l1 + r1`, `B = l0 + r0`, `a = l1 + l0`: a number `m ≤ min(l1, r0)` satisfies
`N m ≤ A B + N l1 - a A`. -/
theorem node_ineq {l1 l0 r1 r0 m : ℝ} (hl1 : 0 ≤ l1) (hl0 : 0 ≤ l0) (hr1 : 0 ≤ r1)
    (hr0 : 0 ≤ r0) (hm1 : m ≤ l1) (hm2 : m ≤ r0) :
    (l1 + l0 + r1 + r0) * m ≤
      (l1 + r1) * (l0 + r0) + (l1 + l0 + r1 + r0) * l1 - (l1 + l0) * (l1 + r1) := by
  have hN : 0 ≤ l1 + l0 + r1 + r0 := by linarith
  rcases le_total l1 r0 with h | h
  · have : (l1 + l0 + r1 + r0) * m ≤ (l1 + l0 + r1 + r0) * l1 := mul_le_mul_of_nonneg_left hm1 hN
    nlinarith
  · have : (l1 + l0 + r1 + r0) * m ≤ (l1 + l0 + r1 + r0) * r0 := mul_le_mul_of_nonneg_left hm2 hN
    nlinarith

/-! ## Offsets -/

/-- Among the offsets `o < 8`, at most one puts `k` and `k + 1` into different blocks
`⌊(· + o) / 8⌋`. -/
theorem card_offsets_ge (k : ℕ) :
    7 ≤ ((Finset.range 8).filter (fun o => (k + o) / 8 = (k + 1 + o) / 8)).card := by
  have hsub : (Finset.range 8).erase (7 - k % 8) ⊆
      (Finset.range 8).filter (fun o => (k + o) / 8 = (k + 1 + o) / 8) := by
    intro o ho
    rw [Finset.mem_erase, Finset.mem_range] at ho
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨ho.2, ?_⟩
    omega
  have hmem : 7 - k % 8 ∈ Finset.range 8 := by rw [Finset.mem_range]; omega
  have := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem hmem, Finset.card_range] at this
  omega

end InducedMatchingCovers
