module

public import FilteredWords.MomentsSampler

@[expose] public section

/-! # Note §5: parameters, dyadic rounding and two-sided pointwise sampling (item 7)

* `t_choice`, `doubling_stops`: an explicit polynomial threshold `tThreshold N ε = 2^30 N^2 / ε^5` beyond
  which every `t` satisfies `t ≥ 1 + 2/b` and `t 2^(-⌊(t-1)b^2/6⌋) ≤ b p_*`, `b = ε/16`, `p_* = 2^(-3N^2)`;
  doubling from `1` therefore stops at a power of two `≤ 2 tThreshold`.
* `exp_neg_le_half_pow_floor`: `exp (-u) ≤ 2^(-⌊u⌋)`.
* `roundProb`: one uniform dyadic grid point selects the word whose half-open cumulative interval
  contains it; `roundProb_close`, `roundProb_zero`, `roundProb_disjoint`, `sum_roundProb`.
* `pstar_bound`: every positive word weight is at least `2^(-3N^2)` of any total.
* `pointwise_sampler`, `pointwise_sampler_rounded`: two-sided relative error `ε`. -/

namespace FilteredWords

open Finset

/-! ## 7(a): choice of `t` -/

lemma nat_sq_le_two_pow_succ (k : ℕ) : k ^ 2 ≤ 2 ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h := (Nat.lt_two_pow_self (n := k))
    have : 2 * k + 1 ≤ 2 ^ (k + 1) := by rw [pow_succ]; omega
    calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
      _ ≤ 2 ^ (k + 1) + 2 ^ (k + 1) := by omega
      _ = 2 ^ (k + 1 + 1) := by ring

/-- The explicit polynomial threshold for `t`. -/
noncomputable def tThreshold (N : ℕ) (ε : ℝ) : ℝ := 2 ^ 30 * (N : ℝ) ^ 2 / ε ^ 5

/-- **Item 7(a).** Every real `t ≥ tThreshold N ε` satisfies `t ≥ 1 + 2/b` and
`t * 2^(-⌊(t-1) b^2/6⌋) ≤ b * p_*` where `b = ε/16`, `p_* = 2^(-3N^2)`. (Only `N ≥ 1` is used.) -/
theorem t_choice {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {t : ℝ}
    (ht : tThreshold N ε ≤ t) :
    1 + 2 / (ε / 16) ≤ t ∧
      t * (1 / 2) ^ ⌊(t - 1) * (ε / 16) ^ 2 / 6⌋₊ ≤ (ε / 16) * (1 / 2) ^ (3 * N ^ 2) := by
  set b := ε / 16 with hb
  set a := b ^ 2 / 6 with ha
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hε5 : 0 < ε ^ 5 := by positivity
  have h5 : 2 ^ 30 * (N : ℝ) ^ 2 ≤ ε ^ 5 * t := by
    unfold tThreshold at ht; rw [div_le_iff₀ hε5] at ht; linarith
  have hε1 : ε ≤ 1 := by linarith
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  have ht0 : 0 ≤ t := by
    by_contra h
    push Not at h
    nlinarith [mul_neg_of_pos_of_neg hε5 h]
  have h2 : 2 ^ 30 * (N : ℝ) ^ 2 ≤ ε ^ 2 * t := by
    have : ε ^ 5 * t = ε ^ 3 * (ε ^ 2 * t) := by ring
    have hx : 0 ≤ ε ^ 2 * t := by positivity
    nlinarith
  have h1 : 2 ^ 30 * (N : ℝ) ^ 2 ≤ ε * t := by
    have : ε ^ 2 * t ≤ ε * t := by nlinarith
    linarith
  -- condition t ≥ 1 + 2/b
  have hcond1 : 1 + 2 / b ≤ t := by
    have : 2 / b = 32 / ε := by rw [hb]; field_simp; norm_num
    rw [this]
    have : 32 / ε ≤ t - 1 := by rw [div_le_iff₀ hε0]; nlinarith
    linarith
  refine ⟨hcond1, ?_⟩
  -- the second condition
  set L : ℕ := 3 * N ^ 2 with hL
  have hLR : (L : ℝ) = 3 * (N : ℝ) ^ 2 := by rw [hL]; push_cast; ring
  have hat : 2 ^ 30 * (N : ℝ) ^ 2 / 1536 ≤ a * t := by
    have : a * t = ε ^ 2 * t / 1536 := by rw [ha, hb]; ring
    rw [this]; linarith
  have ha1 : a ≤ 1 := by
    rw [ha, hb]; have : ε ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have ha0 : 0 < a := by positivity
  have hA : a * t / 2 + L ≤ a * (t - 1) - 1 := by rw [hLR]; nlinarith
  have hy0 : 0 ≤ (t - 1) * b ^ 2 / 6 := by
    have : 1 ≤ t := by linarith [show (0 : ℝ) ≤ 2 / b by positivity]
    have : 0 ≤ t - 1 := by linarith
    positivity
  have hfl := Nat.lt_floor_add_one ((t - 1) * b ^ 2 / 6)
  generalize hn : ⌊(t - 1) * b ^ 2 / 6⌋₊ = n at hfl ⊢
  have hnR : a * (t - 1) - 1 < n := by
    have := hfl
    have e : (t - 1) * b ^ 2 / 6 = a * (t - 1) := by rw [ha]; ring
    rw [e] at this; linarith
  have hLn : L ≤ n := by
    have : (L : ℝ) < n := by linarith [show (0 : ℝ) ≤ a * t / 2 by positivity]
    exact_mod_cast this.le
  obtain ⟨k, hk⟩ : ∃ k, k = n - L := ⟨_, rfl⟩
  have hkR : (k : ℝ) = n - L := by rw [hk, Nat.cast_sub hLn]
  have hk_gt : a * t / 2 < k := by rw [hkR]; linarith
  have hsq : (k : ℝ) ^ 2 ≤ 2 * 2 ^ k := by
    have h : (k : ℝ) ^ 2 ≤ 2 ^ (k + 1) := by exact_mod_cast nat_sq_le_two_pow_succ k
    calc (k : ℝ) ^ 2 ≤ 2 ^ (k + 1) := h
      _ = 2 * 2 ^ k := by ring
  have hba : 8 ≤ b * a ^ 2 * t := by
    have e : b * a ^ 2 * t = ε ^ 5 * t / 37748736 := by rw [ha, hb]; ring
    rw [e, le_div_iff₀ (by norm_num)]; linarith only [h5, hN2]
  have hkey : t ≤ b * 2 ^ k := by
    have hat0 : 0 ≤ a * t / 2 := by positivity
    have hk2 : (a * t / 2) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ hat0 hk_gt.le 2
    have hb0 : 0 < b := by positivity
    -- b * 2^k ≥ b k^2 / 2 ≥ b a^2 t^2 / 8 ≥ t
    have hq1 : b * (a ^ 2 * t ^ 2 / 8) ≤ b * 2 ^ k := by
      apply mul_le_mul_of_nonneg_left _ hb0.le
      calc a ^ 2 * t ^ 2 / 8 = (a * t / 2) ^ 2 / 2 := by ring
        _ ≤ (k : ℝ) ^ 2 / 2 := div_le_div_of_nonneg_right hk2 (by norm_num)
        _ ≤ 2 ^ k := by linarith only [hsq]
    have hq2 : t ≤ b * (a ^ 2 * t ^ 2 / 8) := by
      have e : b * (a ^ 2 * t ^ 2 / 8) = (b * a ^ 2 * t) * t / 8 := by ring
      have := mul_le_mul_of_nonneg_right hba ht0
      rw [e]; linarith only [this]
    linarith only [hq1, hq2]
  have hn_eq : n = L + k := by omega
  rw [hn_eq, pow_add]
  have hpL : (0 : ℝ) < (1 / 2) ^ L := by positivity
  have hpk : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by rw [← mul_pow]; norm_num
  calc t * ((1 / 2) ^ L * (1 / 2) ^ k) ≤ (b * 2 ^ k) * ((1 / 2) ^ L * (1 / 2) ^ k) :=
        mul_le_mul_of_nonneg_right hkey (by positivity)
    _ = b * (1 / 2) ^ L * ((1 / 2) ^ k * 2 ^ k) := by ring
    _ = b * (1 / 2) ^ L := by rw [hpk, mul_one]

/-- **Item 7(a), doubling.** If every real `t ≥ T` (with `T ≥ 1`) satisfies a condition, then the first
power of two satisfying it exists and is at most `2T`. -/
theorem doubling_stops {T : ℝ} (hT : 1 ≤ T) (cond : ℝ → Prop) (hcond : ∀ t, T ≤ t → cond t) :
    ∃ j : ℕ, cond (2 ^ j) ∧ (2 : ℝ) ^ j ≤ 2 * T ∧ ∀ i < j, ¬ cond (2 ^ i) := by
  classical
  have hex : ∃ j : ℕ, T ≤ (2 : ℝ) ^ j := by
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨j, hj.le⟩
  set j0 := Nat.find hex with hj0
  have hj0T : T ≤ (2 : ℝ) ^ j0 := Nat.find_spec hex
  have hj0le : (2 : ℝ) ^ j0 ≤ 2 * T := by
    rcases Nat.eq_zero_or_pos j0 with h | h
    · rw [h]; simp; linarith
    · have hlt : ¬ T ≤ (2 : ℝ) ^ (j0 - 1) := Nat.find_min hex (by omega)
      push Not at hlt
      have e : (2 : ℝ) ^ j0 = 2 * 2 ^ (j0 - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [e]; linarith
  have hex2 : ∃ j : ℕ, cond (2 ^ j) := ⟨j0, hcond _ hj0T⟩
  refine ⟨Nat.find hex2, Nat.find_spec hex2, ?_, fun i hi => Nat.find_min hex2 hi⟩
  have hle : Nat.find hex2 ≤ j0 := Nat.find_min' hex2 (hcond _ hj0T)
  exact le_trans (pow_le_pow_right₀ (by norm_num) hle) hj0le

lemma one_le_tThreshold {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    1 ≤ tThreshold N ε := by
  unfold tThreshold
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε5 : ε ^ 5 ≤ 1 := pow_le_one₀ hε0.le (by linarith)
  rw [le_div_iff₀ (by positivity), one_mul]
  nlinarith

/-- **Item 7(a), doubling from `1`.** Doubling `t = 1, 2, 4, …` until `t ≥ 1 + 2/b` and
`t 2^(-⌊(t-1)b^2/6⌋) ≤ b p_*` stops at a power of two `2^j ≤ 2 tThreshold N ε`. -/
theorem doubling_stops_threshold {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    ∃ j : ℕ, (1 + 2 / (ε / 16) ≤ (2 : ℝ) ^ j ∧
        (2 : ℝ) ^ j * (1 / 2) ^ ⌊((2 : ℝ) ^ j - 1) * (ε / 16) ^ 2 / 6⌋₊ ≤
          (ε / 16) * (1 / 2) ^ (3 * N ^ 2)) ∧
      (2 : ℝ) ^ j ≤ 2 * tThreshold N ε ∧
      ∀ i < j, ¬ (1 + 2 / (ε / 16) ≤ (2 : ℝ) ^ i ∧
        (2 : ℝ) ^ i * (1 / 2) ^ ⌊((2 : ℝ) ^ i - 1) * (ε / 16) ^ 2 / 6⌋₊ ≤
          (ε / 16) * (1 / 2) ^ (3 * N ^ 2)) :=
  doubling_stops (one_le_tThreshold hN hε0 hε)
    (fun t => 1 + 2 / (ε / 16) ≤ t ∧
      t * (1 / 2) ^ ⌊(t - 1) * (ε / 16) ^ 2 / 6⌋₊ ≤ (ε / 16) * (1 / 2) ^ (3 * N ^ 2))
    (fun _ ht => t_choice hN hε0 hε ht)

/-! ## 7(b) -/

/-- **Item 7(b).** `exp (-u) ≤ 2^(-⌊u⌋)` for `u ≥ 0`. -/
theorem exp_neg_le_half_pow_floor {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ (1 / 2) ^ ⌊u⌋₊ := by
  have h1 : Real.exp (-u) ≤ Real.exp (-(⌊u⌋₊ : ℝ)) :=
    Real.exp_le_exp.2 (by linarith [Nat.floor_le hu])
  have h2 : Real.exp (-(⌊u⌋₊ : ℝ)) = Real.exp (-1) ^ ⌊u⌋₊ := by
    rw [← Real.exp_nat_mul]; ring_nf
  have h3 : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [Real.add_one_le_exp 1]
  rw [h2] at h1
  exact h1.trans (pow_le_pow_left₀ (Real.exp_pos _).le h3 _)

/-- The floor form of the stopping condition implies the exponential form used in item 6(c). -/
lemma exp_cond_of_floor_cond {t b B : ℝ} (ht : 1 ≤ t)
    (h : t * (1 / 2) ^ ⌊(t - 1) * b ^ 2 / 6⌋₊ ≤ B) :
    t * Real.exp (-((t - 1) * b ^ 2 / 6)) ≤ B := by
  have hu : 0 ≤ (t - 1) * b ^ 2 / 6 := by
    have : 0 ≤ t - 1 := by linarith
    positivity
  exact le_trans (mul_le_mul_of_nonneg_left (exp_neg_le_half_pow_floor hu) (by linarith)) h

/-! ## 7(c): dyadic rounding -/

/-- Cumulative mass before word `i` (words are `0, 1, 2, …`). -/
def cum (π : ℕ → ℝ) (i : ℕ) : ℝ := ∑ l ∈ range i, π l

/-- Probability that one uniform grid point `k δ`, `δ = 2^(-j)`, `k < 2^j`, lies in the half-open
cumulative interval `[cum i, cum i + π i)` of word `i`, i.e. that word `i` is selected. -/
noncomputable def roundProb (π : ℕ → ℝ) (j i : ℕ) : ℝ :=
  Pr (fun k : Fin (2 ^ j) => cum π i ≤ (k : ℝ) * (1 / 2) ^ j ∧ (k : ℝ) * (1 / 2) ^ j < cum π i + π i)

/-- Number of integers `k < D` in a real half-open interval `[A, B)` with `0 ≤ A ≤ B ≤ D`. -/
lemma card_Ico_real (D : ℕ) {A B : ℝ} (hB : B ≤ D) :
    #(univ.filter fun k : Fin D => A ≤ (k : ℝ) ∧ (k : ℝ) < B) = ⌈B⌉₊ - ⌈A⌉₊ := by
  have h1 : #(univ.filter fun k : Fin D => A ≤ (k : ℝ) ∧ (k : ℝ) < B) =
      #((range D).filter fun k : ℕ => A ≤ (k : ℝ) ∧ (k : ℝ) < B) := by
    have := Fin.sum_univ_eq_sum_range (fun k : ℕ => if A ≤ (k : ℝ) ∧ (k : ℝ) < B then 1 else 0) D
    rw [sum_boole, sum_boole] at this
    exact_mod_cast this
  rw [h1, ← Nat.card_Ico]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico]
  have hBD : ⌈B⌉₊ ≤ D := Nat.ceil_le.2 hB
  constructor
  · rintro ⟨-, h1, h2⟩
    exact ⟨Nat.ceil_le.2 h1, Nat.lt_ceil.2 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by omega, Nat.ceil_le.1 h1, Nat.lt_ceil.1 h2⟩

lemma roundProb_eq (π : ℕ → ℝ) (j i : ℕ) (htot : cum π i + π i ≤ 1) :
    roundProb π j i = ((⌈(cum π i + π i) * 2 ^ j⌉₊ - ⌈cum π i * 2 ^ j⌉₊ : ℕ) : ℝ) / 2 ^ j := by
  classical
  have hD : (0 : ℝ) < 2 ^ j := by positivity
  have hev : ∀ k : Fin (2 ^ j), (cum π i ≤ (k : ℝ) * (1 / 2) ^ j ∧
      (k : ℝ) * (1 / 2) ^ j < cum π i + π i) ↔
      (cum π i * 2 ^ j ≤ (k : ℝ) ∧ (k : ℝ) < (cum π i + π i) * 2 ^ j) := by
    intro k
    rw [one_div_pow, mul_one_div, le_div_iff₀ hD, div_lt_iff₀ hD]
  unfold roundProb
  rw [Pr_eq_Ex]
  unfold Ex
  rw [sum_boole, Fintype.card_fin]
  have hcard : #(univ.filter fun k : Fin (2 ^ j) => cum π i ≤ (k : ℝ) * (1 / 2) ^ j ∧
      (k : ℝ) * (1 / 2) ^ j < cum π i + π i) =
      #(univ.filter fun k : Fin (2 ^ j) => cum π i * 2 ^ j ≤ (k : ℝ) ∧
        (k : ℝ) < (cum π i + π i) * 2 ^ j) := by
    congr 1; ext k; simp only [mem_filter, mem_univ, true_and]; exact hev k
  rw [hcard, card_Ico_real (2 ^ j) (by push_cast; nlinarith)]
  push_cast
  rfl

/-- **Item 7(c).** Each word's selection probability is within `δ = 2^(-j)` of its mass. -/
theorem roundProb_close (π : ℕ → ℝ) (j i : ℕ) (hπ : ∀ l, 0 ≤ π l) (htot : cum π i + π i ≤ 1) :
    |roundProb π j i - π i| ≤ (1 / 2) ^ j := by
  rw [roundProb_eq π j i htot]
  have hD : (0 : ℝ) < 2 ^ j := by positivity
  have hc0 : 0 ≤ cum π i := sum_nonneg fun l _ => hπ l
  set A := cum π i * 2 ^ j
  set B := (cum π i + π i) * 2 ^ j
  have hA0 : 0 ≤ A := by positivity
  have hAB : A ≤ B := by
    have := hπ i
    exact mul_le_mul_of_nonneg_right (by linarith) hD.le
  have hceil : ⌈A⌉₊ ≤ ⌈B⌉₊ := Nat.ceil_mono hAB
  rw [Nat.cast_sub hceil]
  have h1 := Nat.le_ceil A
  have h2 := Nat.ceil_lt_add_one hA0
  have h3 := Nat.le_ceil B
  have h4 := Nat.ceil_lt_add_one (hA0.trans hAB)
  have hBA : B - A = π i * 2 ^ j := by ring
  have e : ((⌈B⌉₊ : ℝ) - ⌈A⌉₊) / 2 ^ j - π i = ((⌈B⌉₊ : ℝ) - ⌈A⌉₊ - (B - A)) / 2 ^ j := by
    rw [hBA]; field_simp
  rw [e, abs_div, abs_of_pos hD, one_div_pow]
  apply div_le_div_of_nonneg_right _ hD.le
  rw [abs_le]; constructor <;> linarith

/-- **Item 7(c).** Zero mass is never selected. -/
theorem roundProb_zero (π : ℕ → ℝ) (j i : ℕ) (h0 : π i = 0) : roundProb π j i = 0 := by
  classical
  unfold roundProb
  rw [h0, add_zero]
  refine le_antisymm ?_ (Pr_nonneg _)
  calc Pr (fun k : Fin (2 ^ j) => cum π i ≤ (k : ℝ) * (1 / 2) ^ j ∧ (k : ℝ) * (1 / 2) ^ j < cum π i)
      ≤ Pr (fun _ : Fin (2 ^ j) => False) := Pr_mono fun k h => by linarith [h.1, h.2]
    _ = 0 := Pr_false

/-- The selection is well defined: distinct words have disjoint half-open intervals. -/
theorem roundProb_disjoint (π : ℕ → ℝ) (hπ : ∀ l, 0 ≤ π l) {i i' : ℕ} (hii' : i < i') (u : ℝ)
    (h : cum π i ≤ u ∧ u < cum π i + π i) : ¬ (cum π i' ≤ u ∧ u < cum π i' + π i') := by
  rintro ⟨h1, -⟩
  have : cum π (i + 1) ≤ cum π i' := by
    unfold cum
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hii') (fun l _ _ => hπ l)
  have e : cum π (i + 1) = cum π i + π i := by unfold cum; rw [sum_range_succ]
  linarith [h.2]

/-- The selection probabilities of the words `0, …, m-1` sum to one when the masses do. -/
theorem sum_roundProb (π : ℕ → ℝ) (j m : ℕ) (hπ : ∀ l, 0 ≤ π l) (h1 : cum π m = 1) :
    ∑ i ∈ range m, roundProb π j i = 1 := by
  have hmono : ∀ i ≤ m, cum π i ≤ 1 := fun i hi => by
    rw [← h1]; unfold cum
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hi) (fun l _ _ => hπ l)
  have hsucc : ∀ i, cum π (i + 1) = cum π i + π i := fun i => by unfold cum; rw [sum_range_succ]
  have hc : ∀ i ∈ range m, roundProb π j i =
      ((⌈cum π (i + 1) * 2 ^ j⌉₊ : ℝ) - ⌈cum π i * 2 ^ j⌉₊) / 2 ^ j := by
    intro i hi
    have him : i + 1 ≤ m := mem_range.1 hi
    rw [roundProb_eq π j i (by rw [← hsucc]; exact hmono _ him), hsucc]
    rw [Nat.cast_sub (Nat.ceil_mono (mul_le_mul_of_nonneg_right
      (by linarith [hπ i]) (by positivity)))]
  rw [sum_congr rfl hc, ← sum_div,
    sum_range_sub (fun i => (⌈cum π i * 2 ^ j⌉₊ : ℝ)) m, h1]
  have h2 : (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by push_cast; ring
  have hc0 : cum π 0 = 0 := by simp [cum]
  rw [hc0, zero_mul, Nat.ceil_zero, Nat.cast_zero, sub_zero, one_mul, h2, Nat.ceil_natCast]
  exact div_self (by positivity)

/-! ## 7(d): the lower bound `p_*` -/

/-- **Item 7(d).** Weights `wt i a ∈ {0} ∪ [2^(-N), 2^N]` on `n ≤ N` positions with at most `2^N`
letters each: every word of positive weight has at least the fraction `2^(-3N^2)` of the total weight
of any set `W` of distinct words. -/
theorem pstar_bound {β : Type*} {N n : ℕ} (hn : n ≤ N) (A : Fin n → Finset β)
    (hA : ∀ i, #(A i) ≤ 2 ^ N) (wt : Fin n → β → ℝ)
    (hwt : ∀ i, ∀ a ∈ A i, wt i a = 0 ∨ ((1 / 2) ^ N ≤ wt i a ∧ wt i a ≤ 2 ^ N))
    (W : Finset (Fin n → β)) (hW : W ⊆ Fintype.piFinset A) (x : Fin n → β)
    (hx : x ∈ Fintype.piFinset A) (hpos : 0 < ∏ i, wt i (x i))
    (hZ : 0 < ∑ y ∈ W, ∏ i, wt i (y i)) :
    (1 / 2) ^ (3 * N ^ 2) ≤ (∏ i, wt i (x i)) / ∑ y ∈ W, ∏ i, wt i (y i) := by
  classical
  have hwt0 : ∀ i, ∀ a ∈ A i, 0 ≤ wt i a := fun i a ha => by
    rcases hwt i a ha with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have hwtle : ∀ i, ∀ a ∈ A i, wt i a ≤ 2 ^ N := fun i a ha => by
    rcases hwt i a ha with h | h
    · rw [h]; positivity
    · exact h.2
  have hxA : ∀ i, x i ∈ A i := Fintype.mem_piFinset.1 hx
  -- lower bound on the weight of `x`
  have hxlow : ((1 / 2 : ℝ) ^ N) ^ n ≤ ∏ i, wt i (x i) := by
    have : ∀ i, (1 / 2 : ℝ) ^ N ≤ wt i (x i) := by
      intro i
      rcases hwt i (x i) (hxA i) with h | h
      · exfalso
        have : ∏ i, wt i (x i) = 0 := prod_eq_zero (mem_univ i) h
        linarith
      · exact h.1
    calc ((1 / 2 : ℝ) ^ N) ^ n = ∏ _i : Fin n, (1 / 2 : ℝ) ^ N := by
          rw [prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ i, wt i (x i) := prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => this i)
  -- upper bound on the total
  have hyup : ∀ y ∈ W, ∏ i, wt i (y i) ≤ ((2 : ℝ) ^ N) ^ n := by
    intro y hy
    have hyA : ∀ i, y i ∈ A i := Fintype.mem_piFinset.1 (hW hy)
    calc ∏ i, wt i (y i) ≤ ∏ _i : Fin n, (2 : ℝ) ^ N :=
          prod_le_prod₀ (fun i _ => hwt0 i _ (hyA i)) (fun i _ => hwtle i _ (hyA i))
      _ = ((2 : ℝ) ^ N) ^ n := by rw [prod_const, card_univ, Fintype.card_fin]
  have hWcard : (#W : ℝ) ≤ ((2 : ℝ) ^ N) ^ n := by
    have h1 : #W ≤ ∏ i, #(A i) := by
      rw [← Fintype.card_piFinset]; exact card_le_card hW
    have h2 : ∏ i, #(A i) ≤ ∏ _i : Fin n, 2 ^ N := prod_le_prod fun i _ => hA i
    rw [prod_const, card_univ, Fintype.card_fin] at h2
    exact_mod_cast h1.trans h2
  have hZup : ∑ y ∈ W, ∏ i, wt i (y i) ≤ ((2 : ℝ) ^ N) ^ n * ((2 : ℝ) ^ N) ^ n := by
    calc ∑ y ∈ W, ∏ i, wt i (y i) ≤ ∑ _y ∈ W, ((2 : ℝ) ^ N) ^ n := sum_le_sum hyup
      _ = #W * ((2 : ℝ) ^ N) ^ n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ N) ^ n * ((2 : ℝ) ^ N) ^ n :=
          mul_le_mul_of_nonneg_right hWcard (by positivity)
  rw [le_div_iff₀ hZ]
  have hNN : n * N ≤ N ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right N hn
  have e1 : ((1 / 2 : ℝ) ^ N) ^ n = (1 / 2) ^ (n * N) := by rw [← pow_mul, mul_comm]
  have e2 : ((2 : ℝ) ^ N) ^ n = 2 ^ (n * N) := by rw [← pow_mul, mul_comm]
  rw [e1] at hxlow
  rw [e2] at hZup
  have hlow2 : (1 / 2 : ℝ) ^ (N ^ 2) ≤ (1 / 2) ^ (n * N) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hNN
  have hup2 : (2 : ℝ) ^ (n * N) ≤ 2 ^ (N ^ 2) := pow_le_pow_right₀ (by norm_num) hNN
  calc (1 / 2 : ℝ) ^ (3 * N ^ 2) * ∑ y ∈ W, ∏ i, wt i (y i)
      ≤ (1 / 2) ^ (3 * N ^ 2) * (2 ^ (N ^ 2) * 2 ^ (N ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hZup.trans (mul_le_mul hup2 hup2 (by positivity) (by positivity))
    _ = (1 / 2) ^ (N ^ 2) := by
        rw [show 3 * N ^ 2 = N ^ 2 + N ^ 2 + N ^ 2 by ring, pow_add, pow_add]
        have : (1 / 2 : ℝ) ^ (N ^ 2) * 2 ^ (N ^ 2) = 1 := by rw [← mul_pow]; norm_num
        calc (1 / 2 : ℝ) ^ N ^ 2 * (1 / 2) ^ N ^ 2 * (1 / 2) ^ N ^ 2 * (2 ^ N ^ 2 * 2 ^ N ^ 2)
            = (1 / 2) ^ N ^ 2 * ((1 / 2) ^ N ^ 2 * 2 ^ N ^ 2) * ((1 / 2) ^ N ^ 2 * 2 ^ N ^ 2) := by
              ring
          _ = (1 / 2) ^ N ^ 2 := by rw [this]; ring
    _ ≤ ∏ i, wt i (x i) := hlow2.trans hxlow

/-! ## 7(e): two-sided pointwise sampling -/

namespace MomentEstimator

variable {Ω α : Type*} [Fintype Ω] (E : MomentEstimator Ω α)

/-- **Item 7(e).** With `C ≤ 3`, `0 < ε ≤ 1/2`, `b = ε/16`, `p = w x/Z ≥ p_*`, `t ≥ 1 + 2/b`,
`t exp (-(t-1) b^2/6) ≤ b p_*`, and a final selection probability within `b p_*` of the pooled
selection probability `Ex (Y/S)`, the final probability is within relative error `ε` of `p`. -/
theorem pointwise_sampler [Nonempty Ω] (hZ : 0 < E.Z) (hC3 : E.C ≤ 3) {x : α} (hx : x ∈ E.acc)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {pstar : ℝ} (hp : pstar ≤ E.w x / E.Z) {t : ℕ}
    (ht1 : 1 + 2 / (ε / 16) ≤ (t : ℝ))
    (ht2 : (t : ℝ) * Real.exp (-(((t : ℝ) - 1) * (ε / 16) ^ 2 / 6)) ≤ (ε / 16) * pstar)
    {P : ℝ} (hP : |P - Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω)| ≤ (ε / 16) * pstar) :
    (1 - ε) * (E.w x / E.Z) ≤ P ∧ P ≤ (1 + ε) * (E.w x / E.Z) := by
  set b := ε / 16 with hb
  set p := E.w x / E.Z with hpdef
  set R := Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω) with hR
  have hb0 : 0 < b := by positivity
  have hb32 : b ≤ 1 / 32 := by rw [hb]; linarith
  have hp0 : 0 ≤ p := div_nonneg (E.w_nonneg x hx) hZ.le
  have h2b : 2 / b ≤ (t : ℝ) - 1 := by linarith
  have hbt : 2 ≤ b * ((t : ℝ) - 1) := by
    rw [div_le_iff₀ hb0] at h2b; linarith
  have htR : (2 : ℝ) ≤ t := by
    have : (32 : ℝ) ≤ 2 / b := by rw [le_div_iff₀ hb0]; linarith
    linarith
  have ht2N : 2 ≤ t := by exact_mod_cast htR
  have hC := E.one_le_C hZ
  have hbp : b * pstar ≤ b * p := mul_le_mul_of_nonneg_left hp hb0.le
  rw [abs_le] at hP
  constructor
  · -- lower bound
    have hlow := E.pooled_lower (by omega : 1 ≤ t) hZ hx
    have hden : 0 < (t : ℝ) - 1 + E.C := by linarith
    have h1 : (t : ℝ) * p / ((t : ℝ) + 2) ≤ (t : ℝ) * p / ((t : ℝ) - 1 + E.C) :=
      div_le_div_of_nonneg_left (by positivity) hden (by linarith)
    have h2 : (1 - b) * p ≤ (t : ℝ) * p / ((t : ℝ) + 2) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have hRl : (1 - b) * p ≤ R := h2.trans (h1.trans hlow)
    nlinarith
  · -- upper bound
    have hup := E.pooled_upper ht2N hZ hC3 hb0 (by linarith) hx
    have hden : 0 < (1 - b) * ((t : ℝ) - 1) := by
      have : (0 : ℝ) < t - 1 := by linarith
      have : 0 < 1 - b := by linarith
      positivity
    have h1 : (t : ℝ) * p / ((1 - b) * ((t : ℝ) - 1)) ≤ (1 + 2 * b) * p := by
      rw [div_le_iff₀ hden]
      have : (t : ℝ) ≤ (1 + 2 * b) * ((1 - b) * ((t : ℝ) - 1)) := by nlinarith
      nlinarith
    have hRu : R ≤ (1 + 2 * b) * p + b * p := by linarith
    nlinarith

/-- **Item 7(e), with the stopping condition in floor form** (as produced by `t_choice`). -/
theorem pointwise_sampler_floor [Nonempty Ω] (hZ : 0 < E.Z) (hC3 : E.C ≤ 3) {x : α}
    (hx : x ∈ E.acc) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {pstar : ℝ}
    (hp : pstar ≤ E.w x / E.Z) {t : ℕ} (ht1 : 1 + 2 / (ε / 16) ≤ (t : ℝ))
    (ht2 : (t : ℝ) * (1 / 2) ^ ⌊((t : ℝ) - 1) * (ε / 16) ^ 2 / 6⌋₊ ≤ (ε / 16) * pstar)
    {P : ℝ} (hP : |P - Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω)| ≤ (ε / 16) * pstar) :
    (1 - ε) * (E.w x / E.Z) ≤ P ∧ P ≤ (1 + ε) * (E.w x / E.Z) := by
  have ht : (1 : ℝ) ≤ t := by linarith [show (0 : ℝ) ≤ 2 / (ε / 16) by positivity]
  exact E.pointwise_sampler hZ hC3 hx hε0 hε hp ht1 (exp_cond_of_floor_cond ht ht2) hP

/-- The pooled distribution on the enumerated accepted words `e 0, …, e (m-1)` for one pooled draw
`ω`: the grouped mass of each word over the total mass (and `0` beyond the `m` words). -/
noncomputable def poolDist (e : ℕ → α) (m : ℕ) {t : ℕ} (ω : Fin t → Ω) (i : ℕ) : ℝ :=
  if i < m then E.poolY (e i) ω / E.poolS ω else 0

lemma abs_Ex_le {Ω' : Type*} [Fintype Ω'] [Nonempty Ω'] {f : Ω' → ℝ} {c : ℝ}
    (h : ∀ ω, |f ω| ≤ c) : |Ex f| ≤ c := by
  rw [abs_le]
  constructor
  · have := Ex_mono (f := fun _ => -c) (g := f) fun ω => (abs_le.1 (h ω)).1
    rwa [Ex_const] at this
  · have := Ex_mono (f := f) (g := fun _ => c) fun ω => (abs_le.1 (h ω)).2
    rwa [Ex_const] at this

/-- **Item 7(e), literal version.** The accepted words are enumerated (ordered) as `e 0, …, e (m-1)`.
For each pooled draw `ω` of `t` lists, the word `e i` is selected by one uniform dyadic grid point of
mesh `δ = 2^(-j) ≤ b p_*` on the ordered half-open intervals of the grouped pooled masses
(`roundProb`); the final selection probability is the expectation of this over the pooled lists.
It is within relative error `ε` of `w (e i) / Z`. -/
theorem pointwise_sampler_rounded [Nonempty Ω] [DecidableEq α] (hZ : 0 < E.Z) (hC3 : E.C ≤ 3) (e : ℕ → α) (m : ℕ)
    (he : Set.InjOn e (range m : Set ℕ)) (hacc : E.acc = (range m).image e) {i : ℕ} (hi : i < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) {pstar : ℝ} (hp : pstar ≤ E.w (e i) / E.Z) {t : ℕ}
    (ht1 : 1 + 2 / (ε / 16) ≤ (t : ℝ))
    (ht2 : (t : ℝ) * Real.exp (-(((t : ℝ) - 1) * (ε / 16) ^ 2 / 6)) ≤ (ε / 16) * pstar)
    {j : ℕ} (hj : (1 / 2 : ℝ) ^ j ≤ (ε / 16) * pstar) :
    (1 - ε) * (E.w (e i) / E.Z) ≤ Ex (fun ω : Fin t → Ω => roundProb (E.poolDist e m ω) j i) ∧
      Ex (fun ω : Fin t → Ω => roundProb (E.poolDist e m ω) j i) ≤
        (1 + ε) * (E.w (e i) / E.Z) := by
  have hxacc : e i ∈ E.acc := by rw [hacc]; exact mem_image_of_mem e (mem_range.2 hi)
  have hacc' : ∀ l ∈ range m, e l ∈ E.acc := fun l hl => by
    rw [hacc]; exact mem_image_of_mem e hl
  have hnonneg : ∀ (ω : Fin t → Ω) l, 0 ≤ E.poolDist e m ω l := fun ω l => by
    unfold poolDist
    split_ifs with h
    · have hl := hacc' l (mem_range.2 h)
      exact div_nonneg (E.poolY_nonneg hl ω) ((E.poolY_nonneg hl ω).trans (E.poolY_le_poolS hl ω))
    · exact le_rfl
  have hsum : ∀ ω : Fin t → Ω, cum (E.poolDist e m ω) m ≤ 1 := fun ω => by
    unfold cum
    have h1 : ∑ l ∈ range m, E.poolDist e m ω l = ∑ l ∈ range m, E.poolY (e l) ω / E.poolS ω :=
      sum_congr rfl fun l hl => by simp [poolDist, mem_range.1 hl]
    have h2 : ∑ l ∈ range m, E.poolY (e l) ω / E.poolS ω = ∑ x ∈ E.acc, E.poolY x ω / E.poolS ω := by
      rw [hacc, sum_image he]
    have h3 : ∑ x ∈ E.acc, E.poolY x ω = E.poolS ω := by
      unfold poolY poolS Zhat; rw [sum_comm]
    rw [h1, h2, ← sum_div, h3]
    exact div_le_one_of_le₀ le_rfl ((sum_nonneg fun k _ => E.Zhat_nonneg _))
  have htot : ∀ ω : Fin t → Ω, cum (E.poolDist e m ω) i + E.poolDist e m ω i ≤ 1 := fun ω => by
    have : cum (E.poolDist e m ω) i + E.poolDist e m ω i = cum (E.poolDist e m ω) (i + 1) := by
      unfold cum; rw [sum_range_succ]
    rw [this]
    refine le_trans ?_ (hsum ω)
    unfold cum
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hi) (fun l _ _ => hnonneg ω l)
  apply E.pointwise_sampler hZ hC3 hxacc hε0 hε hp ht1 ht2
  have hdiff : Ex (fun ω : Fin t → Ω => roundProb (E.poolDist e m ω) j i) -
      Ex (fun ω : Fin t → Ω => E.poolY (e i) ω / E.poolS ω) =
      Ex (fun ω : Fin t → Ω => roundProb (E.poolDist e m ω) j i - E.poolDist e m ω i) := by
    rw [Ex_sub]
    congr 2
    funext ω
    simp [poolDist, hi]
  rw [hdiff]
  refine abs_Ex_le fun ω => ?_
  exact (roundProb_close _ j i (hnonneg ω) (htot ω)).trans hj

/-- **Item 7(e), combined with 7(a).** Any number `t ≥ tThreshold N ε` of pooled lists, with
`p_* = 2^(-3N^2) ≤ w x / Z` (see `pstar_bound`) and a rounding perturbation at most `b p_*`, gives
two-sided relative error `ε`. -/
theorem pointwise_sampler_of_threshold [Nonempty Ω] (hZ : 0 < E.Z) (hC3 : E.C ≤ 3) {x : α}
    (hx : x ∈ E.acc) {N : ℕ} (hN : 1 ≤ N) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hp : (1 / 2 : ℝ) ^ (3 * N ^ 2) ≤ E.w x / E.Z) {t : ℕ} (ht : tThreshold N ε ≤ (t : ℝ))
    {P : ℝ} (hP : |P - Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω)| ≤
      (ε / 16) * (1 / 2) ^ (3 * N ^ 2)) :
    (1 - ε) * (E.w x / E.Z) ≤ P ∧ P ≤ (1 + ε) * (E.w x / E.Z) := by
  obtain ⟨h1, h2⟩ := t_choice hN hε0 hε ht
  exact E.pointwise_sampler_floor hZ hC3 hx hε0 hε hp h1 h2 hP

end MomentEstimator

/-- Non-vacuity: the exact estimator `X x ω = w x` satisfies display (1) with `C = 1`. -/
def MomentEstimator.exact (Ω : Type*) [Fintype Ω] [Nonempty Ω] {α : Type*} (acc : Finset α)
    (w : α → ℝ) (hw : ∀ x ∈ acc, 0 ≤ w x) : MomentEstimator Ω α where
  acc := acc
  X := fun x _ => w x
  w := w
  C := 1
  X_nonneg := fun x hx _ => hw x hx
  w_nonneg := hw
  mean := fun x _ => Ex_const _
  mix := fun x _ => by rw [Ex_const, one_mul]

end FilteredWords
