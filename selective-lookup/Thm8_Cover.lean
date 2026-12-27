module

public import Thm8_Mask

/-!
# Theorem 8: covering read patterns

Paper, "Covering read patterns". For a read pattern `P` let `q i` be the unread fraction of
row `i`, set to zero when it is below `2ℓ/b`. The paper maximizes `(n(x) - a) l / B + log x`
over thresholds `x`; we use the equivalent *dyadic* maximization of

`ψ k = (m k - a) / L - k`,  `m k = #{i : 2^(-k) ≤ q i}`,  `L = B / l`,

over `k ≤ K`. Three facts follow from maximality and from `∑ q i ≥ a - A`:

* `ψ k⋆ ≥ -4` (otherwise a layer-cake bound forces `∑ q i < a - A`);
* `∑_{q i < 2^(-k⋆)} q i ≤ (2 + 1/4) L` (the geometric series of the paper's integral);
* hence `∑_{i ∈ G} (1 - q i) ≤ L (s + 3)` with `s = (m - a)/L`, so `s ≥ -3`, and
  `∑_{i ∈ G} log (1/q i) ≤ L (s + 6)^2` by `q log(1/q) ≤ 1 - q`.

Then `Thm8_Mask.maskAvoid_fraction` and `Thm8_Mask.exists_mask_list` turn this into the
families `𝓕 m` required by `Thm8_Assemble.corr_sq_le_family`.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset Real
open scoped Classical BigOperators

noncomputable section

/-! ### Elementary dyadic sums -/

theorem geom_half_range (n : ℕ) : ∑ i ∈ range n, (1/2 : ℝ) ^ i = 2 - 2 * (1/2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring

theorem geom_half_lin (n : ℕ) :
    ∑ i ∈ range n, ((i : ℝ) + 1) * (1/2 : ℝ) ^ (i + 1) = 2 - ((n : ℝ) + 2) * (1/2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      push_cast
      ring

theorem sum_Ico_half (c K : ℕ) (h : c ≤ K) :
    ∑ j ∈ Ico c (K+1), (1/2:ℝ)^j = 2 * (1/2:ℝ)^c - (1/2:ℝ)^K := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hlen : K + 1 - c = (K - c) + 1 := by omega
  rw [hlen]
  simp only [pow_add]
  rw [← mul_sum, geom_half_range]
  have hKc : (1/2:ℝ)^c * ((1/2:ℝ)^(K - c) * (1/2:ℝ)) = (1/2:ℝ)^K * (1/2:ℝ) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  have : (1/2:ℝ)^(K - c + 1) = (1/2:ℝ)^(K-c) * (1/2:ℝ) := by rw [pow_succ]
  rw [this]
  nlinarith [hKc]

theorem sum_Ico_half_lin (c K : ℕ) :
    ∑ j ∈ Ico (c+1) (K+1), ((j:ℝ) - c) * (1/2:ℝ)^j ≤ 2 * (1/2:ℝ)^c := by
  rw [Finset.sum_Ico_eq_sum_range]
  have hterm : ∀ i ∈ range (K + 1 - (c+1)),
      (((c + 1 + i : ℕ) : ℝ) - c) * (1/2:ℝ)^(c + 1 + i)
        = (1/2:ℝ)^c * (((i:ℝ) + 1) * (1/2:ℝ)^(i+1)) := by
    intro i _
    push_cast
    rw [show c + 1 + i = c + (i + 1) by omega, pow_add]
    ring
  rw [sum_congr rfl hterm, ← mul_sum, geom_half_lin]
  have h1 : (0:ℝ) ≤ ((K + 1 - (c+1) : ℕ) : ℝ) := Nat.cast_nonneg _
  have h2 : (0:ℝ) < (1/2:ℝ)^(K + 1 - (c+1)) := by positivity
  have h3 : (0:ℝ) < (1/2:ℝ)^c := by positivity
  nlinarith [mul_nonneg (le_of_lt h3) (mul_nonneg (by linarith : (0:ℝ) ≤ ((K + 1 - (c+1) : ℕ) : ℝ) + 2) h2.le)]

/-! ### The layer cake -/

variable {B : ℕ}

/-- The coordinates at dyadic level `k`. -/
def levelSet (q : Fin B → ℝ) (k : ℕ) : Finset (Fin B) :=
  univ.filter fun i => (1/2 : ℝ) ^ k ≤ q i

theorem mem_levelSet {q : Fin B → ℝ} {k : ℕ} {i : Fin B} :
    i ∈ levelSet q k ↔ (1/2 : ℝ) ^ k ≤ q i := by simp [levelSet]

theorem levelSet_mono (q : Fin B → ℝ) {k j : ℕ} (h : k ≤ j) : levelSet q k ⊆ levelSet q j := by
  intro i hi
  rw [mem_levelSet] at hi ⊢
  exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) h) hi

/-- Pointwise layer cake with a dyadic error term. -/
theorem layer_point (K c : ℕ) (hcK : c ≤ K + 1) (x : ℝ)
    (hxc : x ≤ 2 * (1/2:ℝ)^c) :
    x ≤ (∑ j ∈ Ico c (K+1), if (1/2:ℝ)^j ≤ x then (1/2:ℝ)^j else 0) + (1/2:ℝ)^K := by
  classical
  set S : Finset ℕ := (Ico c (K+1)).filter (fun j => (1/2:ℝ)^j ≤ x) with hS
  have hsum : (∑ j ∈ Ico c (K+1), if (1/2:ℝ)^j ≤ x then (1/2:ℝ)^j else 0)
      = ∑ j ∈ S, (1/2:ℝ)^j := by
    rw [hS, sum_filter]
  rw [hsum]
  rcases S.eq_empty_or_nonempty with he | hne
  · rw [he, sum_empty, zero_add]
    rcases Nat.lt_or_ge K c with hlt | hge
    · have hc : c = K + 1 := by omega
      have : (2:ℝ) * (1/2:ℝ)^c = (1/2:ℝ)^K := by
        rw [hc, pow_succ]; ring
      linarith [hxc, this]
    · have hKmem : K ∈ Ico c (K+1) := by simp [hge]
      have hnot : ¬ ((1/2:ℝ)^K ≤ x) := by
        intro h
        have hmem : K ∈ S := by rw [hS]; exact mem_filter.mpr ⟨hKmem, h⟩
        rw [he] at hmem
        exact absurd hmem (notMem_empty K)
      linarith [lt_of_not_ge hnot]
  · obtain ⟨j₀, hj₀S, hj₀min⟩ : ∃ j₀ ∈ S, ∀ j ∈ S, j₀ ≤ j :=
      ⟨S.min' hne, S.min'_mem hne, fun j hj => S.min'_le j hj⟩
    have hj₀Ico : j₀ ∈ Ico c (K+1) := (mem_filter.mp hj₀S).1
    have hj₀x : (1/2:ℝ)^j₀ ≤ x := (mem_filter.mp hj₀S).2
    have hc0 : c ≤ j₀ := (mem_Ico.mp hj₀Ico).1
    have h0K : j₀ ≤ K := by have := (mem_Ico.mp hj₀Ico).2; omega
    have hSeq : S = Ico j₀ (K+1) := by
      apply Subset.antisymm
      · intro j hj
        rw [mem_Ico]
        exact ⟨hj₀min j hj, (mem_Ico.mp (mem_filter.mp hj).1).2⟩
      · intro j hj
        rw [mem_Ico] at hj
        rw [hS, mem_filter, mem_Ico]
        refine ⟨⟨le_trans hc0 hj.1, hj.2⟩, ?_⟩
        exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj.1) hj₀x
    rw [hSeq, sum_Ico_half j₀ K h0K]
    -- x ≤ 2 (1/2)^j₀
    have hbound : x ≤ 2 * (1/2:ℝ)^j₀ := by
      rcases Nat.eq_or_lt_of_le hc0 with heq | hlt
      · rw [← heq]; linarith
      · have hprev : j₀ - 1 ∉ S := by
          intro h
          have := hj₀min _ h
          omega
        have hprevIco : j₀ - 1 ∈ Ico c (K+1) := by
          rw [mem_Ico]; omega
        have hnot : ¬ ((1/2:ℝ)^(j₀-1) ≤ x) :=
          fun h => hprev (by rw [hS]; exact mem_filter.mpr ⟨hprevIco, h⟩)
        have hlt' : x < (1/2:ℝ)^(j₀-1) := lt_of_not_ge hnot
        have heq2 : (1/2:ℝ)^(j₀-1) = 2 * (1/2:ℝ)^j₀ := by
          obtain ⟨j', rfl⟩ : ∃ j', j₀ = j' + 1 := ⟨j₀ - 1, by omega⟩
          simp only [Nat.add_sub_cancel, pow_succ]
          ring
        linarith
    linarith

/-- The layer cake summed over a set of coordinates. -/
theorem layer_sum (q : Fin B → ℝ) (K c : ℕ) (hcK : c ≤ K + 1)
    (T : Finset (Fin B)) (hT : ∀ i ∈ T, q i ≤ 2 * (1/2:ℝ)^c) :
    ∑ i ∈ T, q i ≤
      (∑ j ∈ Ico c (K+1), (1/2:ℝ)^j * ((T.filter fun i => (1/2:ℝ)^j ≤ q i).card : ℝ))
        + T.card * (1/2:ℝ)^K := by
  classical
  have hpt : ∀ i ∈ T, q i ≤
      (∑ j ∈ Ico c (K+1), if (1/2:ℝ)^j ≤ q i then (1/2:ℝ)^j else 0) + (1/2:ℝ)^K :=
    fun i hi => layer_point K c hcK (q i) (hT i hi)
  calc ∑ i ∈ T, q i
      ≤ ∑ i ∈ T, ((∑ j ∈ Ico c (K+1), if (1/2:ℝ)^j ≤ q i then (1/2:ℝ)^j else 0)
          + (1/2:ℝ)^K) := sum_le_sum hpt
    _ = (∑ j ∈ Ico c (K+1), ∑ i ∈ T, if (1/2:ℝ)^j ≤ q i then (1/2:ℝ)^j else 0)
          + T.card * (1/2:ℝ)^K := by
        rw [sum_add_distrib, sum_const, nsmul_eq_mul, Finset.sum_comm]
    _ = _ := by
        congr 1
        refine sum_congr rfl fun j _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-! ### The dyadic maximization -/

/-- `q log (1/q) ≤ 1 - q` gives `log₂ (1/q) ≤ (1 - q) (k + 3/2)` when `2^(-k) ≤ q ≤ 1`. -/
theorem logb_inv_le {k : ℕ} {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (hk : (1/2:ℝ)^k ≤ q) :
    Real.logb 2 q⁻¹ ≤ (1 - q) * ((k:ℝ) + 3/2) := by
  have hln2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log q⁻¹ = - Real.log q := Real.log_inv q
  have hqlog : q * Real.log q⁻¹ ≤ 1 - q := by
    have h := Real.log_le_sub_one_of_pos (x := q⁻¹) (by positivity)
    have : q * Real.log q⁻¹ ≤ q * (q⁻¹ - 1) := by
      exact mul_le_mul_of_nonneg_left h hq0.le
    rw [mul_sub, mul_inv_cancel₀ (ne_of_gt hq0), mul_one] at this
    exact this
  have hkb : Real.logb 2 q⁻¹ ≤ (k:ℝ) := by
    rw [Real.logb, hlog, neg_div, neg_le]
    rw [le_div_iff₀ hln2] at *
    have hq2 : (2:ℝ)^(-(k:ℝ)) ≤ q := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [show (1/2:ℝ)^k = ((2:ℝ)^k)⁻¹ by rw [one_div, inv_pow]] at hk
      exact hk
    have := Real.log_le_log (by positivity) hq2
    rw [Real.log_rpow (by norm_num)] at this
    linarith
  have hlogb_nonneg : 0 ≤ Real.logb 2 q⁻¹ := by
    apply Real.logb_nonneg (by norm_num)
    rw [le_inv_comm₀ (by norm_num) hq0]
    simpa using hq1
  have hsplit : Real.logb 2 q⁻¹ = q * Real.logb 2 q⁻¹ + (1 - q) * Real.logb 2 q⁻¹ := by ring
  have h1 : q * Real.logb 2 q⁻¹ ≤ (1 - q) * (3/2) := by
    rw [Real.logb, ← mul_div_assoc, div_le_iff₀ hln2]
    have hlog2 : (2:ℝ)/3 ≤ Real.log 2 := by
      have := Real.log_two_gt_d9
      linarith
    nlinarith [hqlog, sub_nonneg.mpr hq1]
  have h2 : (1 - q) * Real.logb 2 q⁻¹ ≤ (1 - q) * (k:ℝ) :=
    mul_le_mul_of_nonneg_left hkb (by linarith)
  linarith [hsplit, h1, h2]

/-- **The dyadic maximization** of "Covering read patterns". With `L = B / l` and
`∑ q i ≥ a - A`, some level `k ≤ K` has `s = (m - a)/L ≥ -3` and
`∑_{i ∈ G} log₂ (1 / q i) ≤ L (s + 6)^2`, where `G` is the set of coordinates at level `k`
and `m = |G|`. -/
theorem dyadic_choice (q : Fin B → ℝ) (K : ℕ) (hK : 4 ≤ K)
    (_hq0 : ∀ i, 0 ≤ q i) (hq1 : ∀ i, q i ≤ 1)
    (a A L : ℝ) (ha : 0 ≤ a) (hL : 0 < L) (hsum : a - A ≤ ∑ i, q i)
    (hA : A ≤ L/2) (hBK : (B:ℝ) * (1/2:ℝ)^K ≤ L/4) :
    ∃ k : ℕ, k ≤ K ∧ (-3 : ℝ) ≤ (((levelSet q k).card : ℝ) - a)/L ∧
      (∀ i ∈ levelSet q k, 0 < q i) ∧
      ∑ i ∈ levelSet q k, Real.logb 2 (q i)⁻¹
        ≤ L * ((((levelSet q k).card : ℝ) - a)/L + 6)^2 := by
  classical
  set ψ : ℕ → ℝ := fun j => (((levelSet q j).card : ℝ) - a)/L - j with hψ
  obtain ⟨k, hkmem, hkmax⟩ := (range (K+1)).exists_max_image ψ ⟨0, by simp⟩
  have hkK : k ≤ K := by have := mem_range.mp hkmem; omega
  set m : ℕ := (levelSet q k).card with hm
  set s : ℝ := ((m : ℝ) - a)/L with hs
  have hsψ : ψ k = s - k := rfl
  have hBnn : (0:ℝ) ≤ (B:ℝ) := Nat.cast_nonneg _
  have hKsmall : (1/2:ℝ)^K ≤ (1/2:ℝ)^4 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hK
  -- every row count is at most `B`
  have hcard_le : ∀ j, (((levelSet q j).card : ℝ)) ≤ (B:ℝ) := by
    intro j
    have h1 := Finset.card_le_univ (levelSet q j)
    have h2 : (levelSet q j).card ≤ B := by simpa using h1
    exact_mod_cast h2
  -- (F1) the maximum is at least -4
  have hF1 : (-4 : ℝ) ≤ ψ k := by
    by_contra hcon0
    rw [not_le] at hcon0
    have hcon : ψ k < -4 := hcon0
    have hbnd : ∀ j, j ≤ K → (((levelSet q j).card : ℝ)) ≤ a + L * ((j:ℝ) - 4) := by
      intro j hj
      have hjm : j ∈ range (K+1) := mem_range.mpr (by omega)
      have := (hkmax j hjm).trans_lt hcon
      rw [hψ] at this
      simp only at this
      have h2 : (((levelSet q j).card : ℝ) - a)/L < (j:ℝ) - 4 := by linarith
      rw [div_lt_iff₀ hL] at h2
      nlinarith
    have hlayer := layer_sum q K 1 (by omega) univ
      (fun i _ => by have := hq1 i; norm_num; linarith)
    have hfilt : ∀ j : ℕ, ((univ.filter fun i => (1/2:ℝ)^j ≤ q i)) = levelSet q j := fun j => rfl
    simp only [hfilt, card_univ, Fintype.card_fin] at hlayer
    have hstep : ∑ j ∈ Ico 1 (K+1), (1/2:ℝ)^j * (((levelSet q j).card : ℝ))
        ≤ ∑ j ∈ Ico 1 (K+1), (1/2:ℝ)^j * (a + L * ((j:ℝ) - 4)) := by
      refine sum_le_sum fun j hj => ?_
      have hjK : j ≤ K := by have := (mem_Ico.mp hj).2; omega
      exact mul_le_mul_of_nonneg_left (hbnd j hjK) (by positivity)
    have hexp : ∑ j ∈ Ico 1 (K+1), (1/2:ℝ)^j * (a + L * ((j:ℝ) - 4))
        = a * (∑ j ∈ Ico 1 (K+1), (1/2:ℝ)^j)
          + L * (∑ j ∈ Ico 1 (K+1), ((j:ℝ) - 0) * (1/2:ℝ)^j)
          - 4 * L * (∑ j ∈ Ico 1 (K+1), (1/2:ℝ)^j) := by
      rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      ring
    have hσ : ∑ j ∈ Ico 1 (K+1), (1/2:ℝ)^j = 1 - (1/2:ℝ)^K := by
      rw [sum_Ico_half 1 K (by omega)]; norm_num
    have hτ : ∑ j ∈ Ico 1 (K+1), ((j:ℝ) - 0) * (1/2:ℝ)^j ≤ 2 := by
      have := sum_Ico_half_lin 0 K
      simpa using this
    have hτ0 : (0:ℝ) ≤ ∑ j ∈ Ico 1 (K+1), ((j:ℝ) - 0) * (1/2:ℝ)^j :=
      sum_nonneg fun j hj => by
        have : (0:ℝ) ≤ (j:ℝ) := Nat.cast_nonneg j
        positivity
    have hBKs : (B:ℝ) * (1/2:ℝ)^K ≤ L/4 := hBK
    have hfinal : ∑ i, q i ≤ a - 2*L + 4*L*(1/2:ℝ)^K + L/4 := by
      calc ∑ i, q i ≤ _ := hlayer
        _ ≤ (∑ j ∈ Ico 1 (K+1), (1/2:ℝ)^j * (a + L * ((j:ℝ) - 4))) + (B:ℝ) * (1/2:ℝ)^K := by
              linarith
        _ ≤ a - 2*L + 4*L*(1/2:ℝ)^K + L/4 := by
              rw [hexp, hσ]
              have hp : (0:ℝ) < (1/2:ℝ)^K := by positivity
              nlinarith [hτ, hτ0, hBKs, mul_nonneg ha hp.le]
    have h16 : (1/2:ℝ)^K ≤ 1/16 := by
      have : (1/2:ℝ)^4 = 1/16 := by norm_num
      linarith [hKsmall]
    nlinarith [hsum, hfinal, hA, hL]
  -- the chosen level
  have hGpos : ∀ i ∈ levelSet q k, 0 < q i := by
    intro i hi
    have := mem_levelSet.mp hi
    have hp : (0:ℝ) < (1/2:ℝ)^k := by positivity
    linarith
  -- (F2) the tail sum
  have hF2 : ∑ i ∈ univ \ levelSet q k, q i ≤ 2*L + L/4 := by
    have hT : ∀ i ∈ univ \ levelSet q k, q i ≤ 2 * (1/2:ℝ)^(k+1) := by
      intro i hi
      have hni : i ∉ levelSet q k := (mem_sdiff.mp hi).2
      rw [mem_levelSet] at hni
      have : (2:ℝ) * (1/2:ℝ)^(k+1) = (1/2:ℝ)^k := by rw [pow_succ]; ring
      rw [this]
      linarith [lt_of_not_ge hni]
    have hlayer := layer_sum q K (k+1) (by omega) (univ \ levelSet q k) hT
    have hcard : ∀ j ∈ Ico (k+1) (K+1),
        (((univ \ levelSet q k).filter fun i => (1/2:ℝ)^j ≤ q i).card : ℝ) ≤ L * ((j:ℝ) - k) := by
      intro j hj
      have hjk : k + 1 ≤ j := (mem_Ico.mp hj).1
      have hjK : j ≤ K := by have := (mem_Ico.mp hj).2; omega
      have hsub : ((univ \ levelSet q k).filter fun i => (1/2:ℝ)^j ≤ q i)
          = levelSet q j \ levelSet q k := by
        ext i
        simp only [mem_filter, mem_sdiff, mem_univ, true_and, mem_levelSet]
        tauto
      have hGsub : levelSet q k ⊆ levelSet q j := levelSet_mono q (by omega)
      have hcc : (((levelSet q j \ levelSet q k).card : ℝ)) + (((levelSet q k).card : ℝ))
          = (((levelSet q j).card : ℝ)) := by
        exact_mod_cast Finset.card_sdiff_add_card_eq_card hGsub
      rw [hsub]
      -- maximality
      have hjm : j ∈ range (K+1) := mem_range.mpr (by omega)
      have hmax := hkmax j hjm
      rw [hψ] at hmax
      simp only at hmax
      have h2 : (((levelSet q j).card : ℝ) - a)/L - (j:ℝ) ≤ s - (k:ℝ) := hmax
      rw [hs] at h2
      rw [div_sub' (by positivity), div_sub' (by positivity), div_le_div_iff_of_pos_right hL] at h2
      linarith [hcc]
    have hstep : ∑ j ∈ Ico (k+1) (K+1),
        (1/2:ℝ)^j * ((((univ \ levelSet q k).filter fun i => (1/2:ℝ)^j ≤ q i).card : ℝ))
        ≤ ∑ j ∈ Ico (k+1) (K+1), (1/2:ℝ)^j * (L * ((j:ℝ) - k)) :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hcard j hj) (by positivity)
    have hgeo : ∑ j ∈ Ico (k+1) (K+1), (1/2:ℝ)^j * (L * ((j:ℝ) - k)) ≤ L * (2 * (1/2:ℝ)^k) := by
      have h := sum_Ico_half_lin k K
      have heq : ∑ j ∈ Ico (k+1) (K+1), (1/2:ℝ)^j * (L * ((j:ℝ) - k))
          = L * ∑ j ∈ Ico (k+1) (K+1), ((j:ℝ) - k) * (1/2:ℝ)^j := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left h hL.le
    have hpk : (1/2:ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hcT : (((univ \ levelSet q k).card : ℝ)) ≤ (B:ℝ) := by
      have h1 := Finset.card_le_univ (univ \ levelSet q k)
      have h2 : (univ \ levelSet q k).card ≤ B := by simpa using h1
      exact_mod_cast h2
    have hpK : (0:ℝ) < (1/2:ℝ)^K := by positivity
    calc ∑ i ∈ univ \ levelSet q k, q i ≤ _ := hlayer
      _ ≤ L * (2 * (1/2:ℝ)^k) + (B:ℝ) * (1/2:ℝ)^K := by
            have : (((univ \ levelSet q k).card : ℝ)) * (1/2:ℝ)^K ≤ (B:ℝ) * (1/2:ℝ)^K :=
              mul_le_mul_of_nonneg_right hcT hpK.le
            linarith
      _ ≤ 2*L + L/4 := by nlinarith [hBK]
  -- (F3) the deficiency sum
  have hF3 : ∑ i ∈ levelSet q k, (1 - q i) ≤ L * (s + 3) := by
    have hsplit : (∑ i ∈ levelSet q k, q i) + (∑ i ∈ univ \ levelSet q k, q i) = ∑ i, q i := by
      rw [add_comm, Finset.sum_sdiff (subset_univ _)]
    have hGq : (a - A) - (2*L + L/4) ≤ ∑ i ∈ levelSet q k, q i := by linarith
    have hcount : ∑ i ∈ levelSet q k, (1 - q i) = (m:ℝ) - ∑ i ∈ levelSet q k, q i := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, hm]
    have hsL : (m:ℝ) - a = L * s := by
      rw [hs]; field_simp
    rw [hcount]
    nlinarith [hGq, hA, hsL]
  have hdefnn : (0:ℝ) ≤ ∑ i ∈ levelSet q k, (1 - q i) :=
    sum_nonneg fun i _ => by linarith [hq1 i]
  have hs3 : (-3:ℝ) ≤ s := by nlinarith [hF3, hdefnn, hL]
  refine ⟨k, hkK, hs3, hGpos, ?_⟩
  -- (F5)
  have hks : (k:ℝ) ≤ s + 4 := by
    rw [hsψ] at hF1
    linarith
  have hterm : ∑ i ∈ levelSet q k, Real.logb 2 (q i)⁻¹
      ≤ ∑ i ∈ levelSet q k, (1 - q i) * ((k:ℝ) + 3/2) := by
    refine sum_le_sum fun i hi => ?_
    exact logb_inv_le (hGpos i hi) (hq1 i) (mem_levelSet.mp hi)
  have hsum2 : ∑ i ∈ levelSet q k, (1 - q i) * ((k:ℝ) + 3/2)
      = (∑ i ∈ levelSet q k, (1 - q i)) * ((k:ℝ) + 3/2) := by rw [sum_mul]
  have hknn : (0:ℝ) ≤ (k:ℝ) + 3/2 := by positivity
  calc ∑ i ∈ levelSet q k, Real.logb 2 (q i)⁻¹ ≤ _ := hterm
    _ = (∑ i ∈ levelSet q k, (1 - q i)) * ((k:ℝ) + 3/2) := hsum2
    _ ≤ (L * (s + 3)) * ((k:ℝ) + 3/2) := mul_le_mul_of_nonneg_right hF3 hknn
    _ ≤ (L * (s + 3)) * (s + 11/2) := by
        refine mul_le_mul_of_nonneg_left (by linarith) ?_
        nlinarith [hL, hs3]
    _ ≤ L * (s + 6)^2 := by nlinarith [hL, hs3]

/-! ### The parameters of the cover -/

/-- `l = log₂ b`. -/
def lval (b : ℕ) : ℝ := Real.logb 2 b

/-- `a = B - t/b`. -/
def aval (b B t : ℕ) : ℝ := (B : ℝ) - (t : ℝ) / b

/-- `L = B / l`. -/
def Lval (b B : ℕ) : ℝ := (B : ℝ) / lval b

/-- `s_m = (m - a) / L = (m - a) l / B`. -/
def sval (b B t m : ℕ) : ℝ := ((m : ℝ) - aval b B t) / Lval b B

/-- The avoidance fraction at `m` free rows. -/
def prval (b B t m : ℕ) : ℝ := Real.exp (-(12 * (B : ℝ) * (sval b B t m + 6) ^ 2))

/-- The number of masks sampled at `m` free rows. -/
def Nval (b B t m : ℕ) : ℕ := ⌈((B : ℝ) * b) / prval b B t m⌉₊ + 1

/-- The exponent `k_m` of `|𝓕 m| ≤ exp (B k_m)`. -/
def coverK (b B t m : ℕ) : ℕ := ⌈12 * (sval b B t m + 6) ^ 2⌉₊ + 2

/-- The row counts that can occur. -/
def coverS (b B t : ℕ) : Finset ℕ := (range (B + 1)).filter fun m => (-3 : ℝ) ≤ sval b B t m

theorem one_le_lval {b : ℕ} (hb : 2 ≤ b) : 1 ≤ lval b := by
  have h2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hln2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log (b : ℝ) := Real.log_le_log (by norm_num) h2
  rw [lval, Real.logb, le_div_iff₀ hln2]
  linarith

theorem ellOf_le_logb {b : ℕ} (hb : 2 ≤ b) : (ellOf b : ℝ) ≤ 8 * lval b := by
  have hl1 : 1 ≤ lval b := one_le_lval hb
  have hself : Real.logb 2 (2:ℝ) = 1 := by
    rw [Real.logb, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  have hc1 : 1 ≤ Nat.clog 2 b := Nat.clog_pos (by norm_num) hb
  have hpow : 2 ^ (Nat.clog 2 b - 1) < b := Nat.pow_pred_clog_lt_self 2 hb
  have hpowR : ((2 : ℝ)) ^ (Nat.clog 2 b - 1) < (b : ℝ) := by exact_mod_cast hpow
  have hlogb : Real.logb 2 ((2 : ℝ) ^ (Nat.clog 2 b - 1)) < Real.logb 2 (b : ℝ) :=
    Real.logb_lt_logb (by norm_num) (by positivity) hpowR
  rw [Real.logb_pow, hself, mul_one] at hlogb
  have hcast : ((Nat.clog 2 b - 1 : ℕ) : ℝ) = ((Nat.clog 2 b : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub hc1]
    norm_num
  rw [hcast] at hlogb
  have hcle : ((Nat.clog 2 b : ℕ) : ℝ) ≤ lval b + 1 := by rw [lval]; linarith
  have hfin : (ellOf b : ℝ) = 4 * ((Nat.clog 2 b : ℕ) : ℝ) := by
    rw [ellOf]; push_cast; ring
  rw [hfin]
  linarith

/-! ### The unread fractions of a read pattern -/

/-- The unread fraction of row `i`, truncated to zero below `2ℓ/b`. -/
def unreadFrac (b B : ℕ) (P : Finset (Pos b B)) (i : Fin B) : ℝ :=
  if 2 * ellOf b ≤ rowUnread P i then (rowUnread P i : ℝ) / b else 0

theorem unreadFrac_nonneg {b B : ℕ} (P : Finset (Pos b B)) (i : Fin B) :
    0 ≤ unreadFrac b B P i := by
  unfold unreadFrac
  split_ifs with h
  · positivity
  · exact le_rfl

theorem unreadFrac_le_one {b B : ℕ} (hb : 0 < b) (P : Finset (Pos b B)) (i : Fin B) :
    unreadFrac b B P i ≤ 1 := by
  unfold unreadFrac
  have hub : rowUnread P i ≤ b := Nat.sub_le _ _
  have hubR : ((rowUnread P i : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast hub
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  split_ifs with h
  · rw [div_le_one hbR]; exact hubR
  · norm_num

theorem sum_rowReads {b B : ℕ} (P : Finset (Pos b B)) :
    ∑ i : Fin B, (rowReads P i).card = P.card := by
  classical
  have h1 : ∀ i : Fin B, (rowReads P i).card = ∑ j : Fin b, if (i, j) ∈ P then 1 else 0 := by
    intro i
    rw [rowReads, card_filter]
  rw [sum_congr rfl fun i _ => h1 i,
    ← Fintype.sum_prod_type (f := fun p : Pos b B => if p ∈ P then (1:ℕ) else 0)]
  rw [← card_filter]
  congr 1
  ext p
  simp

theorem sum_unreadFrac_ge {b B t : ℕ} (hb : 0 < b) (P : Finset (Pos b B)) (hP : P.card ≤ t) :
    aval b B t - 2 * (ellOf b : ℝ) * B / b ≤ ∑ i, unreadFrac b B P i := by
  classical
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hkey : ∀ i : Fin B, ((rowUnread P i : ℕ) : ℝ) / b - 2 * (ellOf b : ℝ) / b
      ≤ unreadFrac b B P i := by
    intro i
    unfold unreadFrac
    split_ifs with h
    · have hnn : (0 : ℝ) ≤ 2 * (ellOf b : ℝ) / b := by positivity
      linarith
    · have hlt : ((rowUnread P i : ℕ) : ℝ) < 2 * (ellOf b : ℝ) := by
        have h2 : (rowUnread P i : ℝ) < ((2 * ellOf b : ℕ) : ℝ) := by
          exact_mod_cast Nat.lt_of_not_le h
        push_cast at h2
        linarith
      have hnp : ((rowUnread P i : ℕ) : ℝ) / b - 2 * (ellOf b : ℝ) / b ≤ 0 := by
        rw [sub_nonpos, div_le_div_iff_of_pos_right hbR]
        linarith
      linarith
  have hsumlow : ∑ i : Fin B, (((rowUnread P i : ℕ) : ℝ) / b - 2 * (ellOf b : ℝ) / b)
      ≤ ∑ i, unreadFrac b B P i := sum_le_sum fun i _ => hkey i
  have hcard : ∑ i : Fin B, ((rowUnread P i : ℕ) : ℝ) = (B : ℝ) * b - P.card := by
    have h1 : ∀ i : Fin B, ((rowUnread P i : ℕ) : ℝ) = (b : ℝ) - ((rowReads P i).card : ℝ) := by
      intro i
      rw [rowUnread]
      have hle : (rowReads P i).card ≤ b := by
        have hcl := Finset.card_le_univ (rowReads P i)
        simpa using hcl
      exact Nat.cast_sub hle
    rw [sum_congr rfl fun i _ => h1 i, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    congr 1
    have hsr := sum_rowReads P
    exact_mod_cast congrArg (fun n : ℕ => (n : ℝ)) hsr
  have hPR : ((P.card : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast hP
  have hexp : ∑ i : Fin B, (((rowUnread P i : ℕ) : ℝ) / b - 2 * (ellOf b : ℝ) / b)
      = ((B : ℝ) * b - P.card) / b - (B : ℝ) * (2 * (ellOf b : ℝ) / b) := by
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_div, hcard]
  rw [hexp] at hsumlow
  have hfield : ((B : ℝ) * b - P.card) / b = (B : ℝ) - (P.card : ℝ) / b := by
    field_simp
  rw [hfield] at hsumlow
  have hdiv : (P.card : ℝ) / b ≤ (t : ℝ) / b := by
    exact (div_le_div_iff_of_pos_right hbR).mpr hPR
  rw [aval]
  have hre : (B : ℝ) * (2 * (ellOf b : ℝ) / b) = 2 * (ellOf b : ℝ) * B / b := by ring
  rw [hre] at hsumlow
  linarith

/-! ### The avoidance fraction of a read pattern -/

/-- **Covering a single read pattern.** Some row count `m` with `s_m ≥ -3` has an avoidance
fraction at least `prval`. -/
theorem cover_key {b B t : ℕ} (hb : 4 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b)
    (hell : 4 * (ellOf b : ℝ) * lval b ≤ (b : ℝ)) (hpw : 4 * lval b ≤ (2 : ℝ) ^ b)
    (P : Finset (Pos b B)) (hP : P.card ≤ t) :
    ∃ m ∈ coverS b B t,
      prval b B t m * ((maskSpace b B (ellOf b) m).card : ℝ)
        ≤ ((maskAvoid (ellOf b) m P).card : ℝ) := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hb0 : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hl1 : 1 ≤ lval b := one_le_lval hb2
  have hlpos : (0 : ℝ) < lval b := by linarith
  have hLpos : (0 : ℝ) < Lval b B := by
    rw [Lval]; positivity
  have hell1 : 1 ≤ ellOf b := one_le_ellOf hb2
  have hellR : (1 : ℝ) ≤ (ellOf b : ℝ) := by exact_mod_cast hell1
  set q : Fin B → ℝ := unreadFrac b B P with hq
  -- the hypotheses of the dyadic maximization
  have haval : 0 ≤ aval b B t := by
    rw [aval, sub_nonneg, div_le_iff₀ hbR]
    have : (t : ℝ) ≤ (B : ℝ) * b := by exact_mod_cast ht
    linarith
  have hA : 2 * (ellOf b : ℝ) * B / b ≤ Lval b B / 2 := by
    rw [Lval, div_le_div_iff₀ hbR (by norm_num), div_mul_eq_mul_div, le_div_iff₀ hlpos]
    nlinarith [hell, hBR, hlpos, hellR]
  have hBK : (B : ℝ) * (1/2 : ℝ) ^ b ≤ Lval b B / 4 := by
    have hpb : (0 : ℝ) < (2 : ℝ) ^ b := by positivity
    have hhalf : (1/2 : ℝ) ^ b = 1 / (2 : ℝ) ^ b := by
      rw [div_pow, one_pow]
    rw [Lval, hhalf, div_div, mul_one_div, div_le_div_iff₀ hpb (by positivity)]
    nlinarith [hpw, hBR, hlpos]
  obtain ⟨k, hkK, hs3, hGpos, hlogsum⟩ :=
    dyadic_choice q b hb (fun i => unreadFrac_nonneg P i) (fun i => unreadFrac_le_one hb0 P i)
      (aval b B t) (2 * (ellOf b : ℝ) * B / b) (Lval b B) haval hLpos
      (sum_unreadFrac_ge hb0 P hP) hA hBK
  set G : Finset (Fin B) := levelSet q k with hG
  set m : ℕ := G.card with hm
  have hmB : m ≤ B := by
    have h1 := Finset.card_le_univ G
    have : G.card ≤ B := by simpa using h1
    exact this
  have hsm : sval b B t m = ((m : ℝ) - aval b B t) / Lval b B := rfl
  have hmS : m ∈ coverS b B t := by
    rw [coverS, mem_filter, mem_range]
    exact ⟨by omega, by rw [hsm]; exact hs3⟩
  set s : ℝ := sval b B t m with hs
  -- the rows of `G` are lightly read
  have hrow : ∀ i ∈ G, 2 * ellOf b ≤ rowUnread P i := by
    intro i hi
    have hpos := hGpos i hi
    by_contra hcon
    rw [hq, unreadFrac] at hpos
    simp only [hcon, ite_false] at hpos
    exact lt_irrefl _ hpos
  have hqval : ∀ i ∈ G, q i = (rowUnread P i : ℝ) / b := by
    intro i hi
    have hc := hrow i hi
    rw [hq, unreadFrac]
    simp only [hc, ite_true]
  -- the product bound
  have hsq9 : (9 : ℝ) ≤ (s + 6) ^ 2 := by nlinarith [hs3]
  have hprodexp : ∏ i ∈ G, (q i) ^ (2 * ellOf b)
      = Real.exp (∑ i ∈ G, ((2 * ellOf b : ℕ) : ℝ) * Real.log (q i)) := by
    rw [Real.exp_sum]
    refine prod_congr rfl fun i hi => ?_
    have := hGpos i hi
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have hlogconv : ∑ i ∈ G, ((2 * ellOf b : ℕ) : ℝ) * Real.log (q i)
      = -(((2 * ellOf b : ℕ) : ℝ) * Real.log 2) * ∑ i ∈ G, Real.logb 2 (q i)⁻¹ := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have h2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [Real.logb, Real.log_inv]
    field_simp
  have hcoef : (0 : ℝ) ≤ ((2 * ellOf b : ℕ) : ℝ) * Real.log 2 := by
    have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hprodlow : Real.exp (-(((2 * ellOf b : ℕ) : ℝ) * Real.log 2)
        * (Lval b B * (s + 6) ^ 2)) ≤ ∏ i ∈ G, (q i) ^ (2 * ellOf b) := by
    rw [hprodexp, hlogconv]
    refine Real.exp_le_exp.mpr ?_
    have hs' : ∑ i ∈ G, Real.logb 2 (q i)⁻¹ ≤ Lval b B * (s + 6) ^ 2 := by
      rw [hsm]; exact hlogsum
    nlinarith [hcoef, hs']
  -- turn it into the probability bound
  have hellL : 2 * (ellOf b : ℝ) * Lval b B ≤ 16 * B := by
    have h8 := ellOf_le_logb hb2
    rw [Lval]
    rw [mul_div_assoc', div_le_iff₀ hlpos]
    nlinarith [h8, hBR, hlpos]
  have hlog2 : Real.log 2 ≤ 0.6931471808 := le_of_lt Real.log_two_lt_d9
  have hcast2 : ((2 * ellOf b : ℕ) : ℝ) = 2 * (ellOf b : ℝ) := by push_cast; ring
  have hkeyexp : prval b B t m * ((B.choose m : ℕ) : ℝ)
      ≤ Real.exp (-(((2 * ellOf b : ℕ) : ℝ) * Real.log 2) * (Lval b B * (s + 6) ^ 2)) := by
    have hch : ((B.choose m : ℕ) : ℝ) ≤ (2 : ℝ) ^ B := by
      have hnat : B.choose m ≤ 2 ^ B := by
        calc B.choose m ≤ ∑ i ∈ range (B + 1), B.choose i :=
              single_le_sum (f := fun i => B.choose i) (fun i _ => Nat.zero_le _)
                (mem_range.mpr (by omega))
          _ = 2 ^ B := Nat.sum_range_choose B
      exact_mod_cast hnat
    have h2B : (2 : ℝ) ^ B = Real.exp (Real.log 2 * B) := by
      rw [← Real.rpow_natCast (2 : ℝ) B, Real.rpow_def_of_pos (by norm_num)]
    have hpr : prval b B t m = Real.exp (-(12 * (B : ℝ) * (s + 6) ^ 2)) := by
      rw [prval, ← hs]
    have hlog2pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    have hX : (0 : ℝ) ≤ (s + 6) ^ 2 := sq_nonneg _
    have hprod1 : 2 * (ellOf b : ℝ) * Lval b B * (s + 6) ^ 2 ≤ 16 * (B : ℝ) * (s + 6) ^ 2 :=
      mul_le_mul_of_nonneg_right hellL hX
    have hprod2 : Real.log 2 * (2 * (ellOf b : ℝ) * Lval b B * (s + 6) ^ 2)
        ≤ Real.log 2 * (16 * (B : ℝ) * (s + 6) ^ 2) :=
      mul_le_mul_of_nonneg_left hprod1 hlog2pos.le
    have hA1 : Real.log 2 * (16 * (B : ℝ) * (s + 6) ^ 2)
        ≤ 0.6931471808 * (16 * (B : ℝ) * (s + 6) ^ 2) :=
      mul_le_mul_of_nonneg_right hlog2 (by positivity)
    have hA2 : Real.log 2 * (B : ℝ) ≤ 0.6931471808 * (B : ℝ) :=
      mul_le_mul_of_nonneg_right hlog2 (by linarith)
    have hA3 : (B : ℝ) ≤ (B : ℝ) * (s + 6) ^ 2 / 9 := by nlinarith [hsq9, hBR]
    calc prval b B t m * ((B.choose m : ℕ) : ℝ)
        ≤ Real.exp (-(12 * (B : ℝ) * (s + 6) ^ 2)) * Real.exp (Real.log 2 * B) := by
          rw [hpr]
          exact mul_le_mul_of_nonneg_left (by rw [← h2B]; exact hch) (Real.exp_pos _).le
      _ = Real.exp (-(12 * (B : ℝ) * (s + 6) ^ 2) + Real.log 2 * B) := (Real.exp_add _ _).symm
      _ ≤ _ := by
          refine Real.exp_le_exp.mpr ?_
          rw [hcast2]
          linarith [hprod2, hA1, hA2, hA3]
  -- combine with the mask count
  have hchpos : (0 : ℝ) < ((B.choose m : ℕ) : ℝ) := by
    have hp := Nat.choose_pos hmB
    exact_mod_cast hp
  have hms : (0 : ℝ) ≤ ((maskSpace b B (ellOf b) m).card : ℝ) := Nat.cast_nonneg _
  have hfrac := maskAvoid_fraction (b := b) (B := B) (ellOf b) m P hm.symm hmB hb0 hrow
  have hpq : ∏ i ∈ G, ((rowUnread P i : ℝ) / b) ^ (2 * ellOf b)
      = ∏ i ∈ G, (q i) ^ (2 * ellOf b) :=
    prod_congr rfl fun i hi => by rw [hqval i hi]
  rw [hpq] at hfrac
  refine ⟨m, hmS, ?_⟩
  have hstep : prval b B t m * ((maskSpace b B (ellOf b) m).card : ℝ) * ((B.choose m : ℕ) : ℝ)
      ≤ ((maskAvoid (ellOf b) m P).card : ℝ) * ((B.choose m : ℕ) : ℝ) := by
    calc prval b B t m * ((maskSpace b B (ellOf b) m).card : ℝ) * ((B.choose m : ℕ) : ℝ)
        = (prval b B t m * ((B.choose m : ℕ) : ℝ)) *
            ((maskSpace b B (ellOf b) m).card : ℝ) := by ring
      _ ≤ Real.exp (-(((2 * ellOf b : ℕ) : ℝ) * Real.log 2) * (Lval b B * (s + 6) ^ 2)) *
            ((maskSpace b B (ellOf b) m).card : ℝ) := mul_le_mul_of_nonneg_right hkeyexp hms
      _ ≤ (∏ i ∈ G, (q i) ^ (2 * ellOf b)) * ((maskSpace b B (ellOf b) m).card : ℝ) :=
            mul_le_mul_of_nonneg_right hprodlow hms
      _ ≤ ((B.choose m : ℕ) : ℝ) * ((maskAvoid (ellOf b) m P).card : ℝ) := hfrac
      _ = ((maskAvoid (ellOf b) m P).card : ℝ) * ((B.choose m : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right hstep hchpos

theorem maskSpace_nonempty {b B ℓ m : ℕ} (hm : m ≤ B) (hl : ℓ ≤ b) :
    (maskSpace b B ℓ m).Nonempty := by
  classical
  obtain ⟨G, -, hGc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin B))) (n := m)
    (by simpa using hm)
  obtain ⟨F, -, hFc⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin b))) (n := ℓ)
    (by simpa using hl)
  exact ⟨(G, fun _ => F), mem_maskSpace.mpr ⟨hGc, fun _ => hFc⟩⟩

theorem prval_pos (b B t m : ℕ) : 0 < prval b B t m := Real.exp_pos _

theorem prval_le_one (b B t m : ℕ) : prval b B t m ≤ 1 := by
  rw [prval]
  refine Real.exp_le_one_iff.mpr ?_
  have : (0 : ℝ) ≤ 12 * (B : ℝ) * (sval b B t m + 6) ^ 2 := by positivity
  linarith

theorem Nval_le_exp {b B t : ℕ} (hb : 1 ≤ b) (hB : 1 ≤ B)
    (hln : ((B : ℝ) * b + 2) ≤ Real.exp (2 * B)) (m : ℕ) :
    ((Nval b B t m : ℕ) : ℝ) ≤ Real.exp ((B : ℝ) * coverK b B t m) := by
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  set E : ℝ := 12 * (sval b B t m + 6) ^ 2 with hE
  have hE0 : (0 : ℝ) ≤ E := by rw [hE]; positivity
  have hpr : prval b B t m = Real.exp (-((B : ℝ) * E)) := by
    rw [prval, hE]; ring_nf
  have hprpos : (0 : ℝ) < prval b B t m := prval_pos b B t m
  have hdiv : ((B : ℝ) * b) / prval b B t m = ((B : ℝ) * b) * Real.exp ((B : ℝ) * E) := by
    rw [hpr, Real.exp_neg, div_inv_eq_mul]
  have hceil : ((⌈((B : ℝ) * b) / prval b B t m⌉₊ : ℕ) : ℝ)
      ≤ ((B : ℝ) * b) / prval b B t m + 1 :=
    le_of_lt (Nat.ceil_lt_add_one (by positivity))
  have hN : ((Nval b B t m : ℕ) : ℝ) ≤ ((B : ℝ) * b) * Real.exp ((B : ℝ) * E) + 2 := by
    rw [Nval]
    push_cast
    rw [← hdiv]
    linarith
  have hexp1 : (1 : ℝ) ≤ Real.exp ((B : ℝ) * E) := Real.one_le_exp (by positivity)
  have hstep : ((B : ℝ) * b) * Real.exp ((B : ℝ) * E) + 2
      ≤ ((B : ℝ) * b + 2) * Real.exp ((B : ℝ) * E) := by nlinarith [hexp1]
  have hstep2 : ((B : ℝ) * b + 2) * Real.exp ((B : ℝ) * E)
      ≤ Real.exp (2 * B) * Real.exp ((B : ℝ) * E) :=
    mul_le_mul_of_nonneg_right hln (Real.exp_pos _).le
  have hck : (B : ℝ) * E + 2 * B ≤ (B : ℝ) * coverK b B t m := by
    have hcl : E ≤ ((⌈E⌉₊ : ℕ) : ℝ) := Nat.le_ceil E
    have hcast : ((coverK b B t m : ℕ) : ℝ) = ((⌈E⌉₊ : ℕ) : ℝ) + 2 := by
      rw [coverK, hE]; push_cast; ring
    rw [hcast]
    nlinarith [hBR, hcl]
  calc ((Nval b B t m : ℕ) : ℝ) ≤ _ := hN
    _ ≤ ((B : ℝ) * b + 2) * Real.exp ((B : ℝ) * E) := hstep
    _ ≤ Real.exp (2 * B) * Real.exp ((B : ℝ) * E) := hstep2
    _ = Real.exp ((B : ℝ) * E + 2 * B) := by rw [← Real.exp_add]; ring_nf
    _ ≤ Real.exp ((B : ℝ) * coverK b B t m) := Real.exp_le_exp.mpr hck

/-- **The mask families** of "Covering read patterns". -/
theorem exists_cover {b B t : ℕ} (hb : 4 ≤ b) (hB : 1 ≤ B) (ht : t ≤ B * b)
    (hell : 4 * (ellOf b : ℝ) * lval b ≤ (b : ℝ)) (hpw : 4 * lval b ≤ (2 : ℝ) ^ b)
    (hln : ((B : ℝ) * b + 2) ≤ Real.exp (2 * B)) :
    ∃ 𝓕 : ℕ → Finset (Mask b B),
      (∀ m, ∀ ω ∈ 𝓕 m, ω.Exact (ellOf b) ∧ ω.1.card = m) ∧
      (∀ P : Finset (Pos b B), P.card ≤ t →
        ∃ m ∈ coverS b B t, ∃ ω ∈ 𝓕 m, ∀ p ∈ P, ¬ ω.free p) ∧
      (∀ m, ((𝓕 m).card : ℝ) ≤ Real.exp ((B : ℝ) * coverK b B t m)) := by
  classical
  have hb2 : 2 ≤ b := by omega
  have hl1 : 1 ≤ lval b := one_le_lval hb2
  have hell1 : 1 ≤ ellOf b := one_le_ellOf hb2
  have hellR : (1 : ℝ) ≤ (ellOf b : ℝ) := by exact_mod_cast hell1
  have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 1 ≤ b)
  have hBR : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hℓb : ellOf b ≤ b := by
    have h4 : (4 : ℝ) * (ellOf b : ℝ) ≤ (b : ℝ) := by nlinarith [hell, hellR, hl1]
    have hle : ((ellOf b : ℕ) : ℝ) ≤ (b : ℝ) := by linarith
    exact_mod_cast hle
  -- a row count for each pattern
  have hchoose : ∀ P : Finset (Pos b B), ∃ m : ℕ, P.card ≤ t →
      (m ∈ coverS b B t ∧
        prval b B t m * ((maskSpace b B (ellOf b) m).card : ℝ)
          ≤ ((maskAvoid (ellOf b) m P).card : ℝ)) := by
    intro P
    by_cases hP : P.card ≤ t
    · obtain ⟨m, h1, h2⟩ := cover_key hb hB ht hell hpw P hP
      exact ⟨m, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hP⟩
  choose mP hmP using hchoose
  set Good : ℕ → Finset (Pos b B) → Finset (Mask b B) := fun m P =>
    if mP P = m ∧ P.card ≤ t then maskAvoid (ellOf b) m P else maskSpace b B (ellOf b) m
    with hGood
  have hGsub : ∀ m P, Good m P ⊆ maskSpace b B (ellOf b) m := by
    intro m P
    simp only [hGood]
    split_ifs with h
    · exact filter_subset _ _
    · exact Subset.rfl
  have hprG : ∀ m P, prval b B t m * ((maskSpace b B (ellOf b) m).card : ℝ)
      ≤ ((Good m P).card : ℝ) := by
    intro m P
    simp only [hGood]
    split_ifs with h
    · obtain ⟨hmp, hPt⟩ := h
      have := (hmP P hPt).2
      rw [hmp] at this
      exact this
    · have h1 : prval b B t m ≤ 1 := prval_le_one b B t m
      have h2 : (0 : ℝ) ≤ ((maskSpace b B (ellOf b) m).card : ℝ) := Nat.cast_nonneg _
      nlinarith
  -- the union bound
  have hcardPat : (Fintype.card (Finset (Pos b B)) : ℝ) = (2 : ℝ) ^ (B * b) := by
    rw [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hunion : ∀ m, (Fintype.card (Finset (Pos b B)) : ℝ) *
      (1 - prval b B t m) ^ (Nval b B t m) < 1 := by
    intro m
    set pr := prval b B t m with hpr
    have hpr0 : 0 < pr := prval_pos b B t m
    have hpr1 : pr ≤ 1 := prval_le_one b B t m
    have hN : (pr : ℝ) * (Nval b B t m : ℕ) ≥ (B : ℝ) * b + pr := by
      have hceil : ((B : ℝ) * b) / pr ≤ ((⌈((B : ℝ) * b) / pr⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
      have hNv : ((Nval b B t m : ℕ) : ℝ) = ((⌈((B : ℝ) * b) / pr⌉₊ : ℕ) : ℝ) + 1 := by
        rw [Nval, hpr]; push_cast; ring
      rw [hNv]
      have : ((B : ℝ) * b) / pr * pr = (B : ℝ) * b := by field_simp
      nlinarith [hceil, hpr0]
    have h1mp : (1 : ℝ) - pr ≤ Real.exp (-pr) := by
      have := Real.add_one_le_exp (-pr)
      linarith
    have h1nn : (0 : ℝ) ≤ 1 - pr := by linarith
    have hpow : (1 - pr) ^ (Nval b B t m) ≤ Real.exp (-pr) ^ (Nval b B t m) :=
      pow_le_pow_left₀ h1nn h1mp _
    have hexpn : Real.exp (-pr) ^ (Nval b B t m)
        = Real.exp (-(pr * (Nval b B t m : ℕ))) := by
      rw [← Real.exp_nat_mul]
      ring_nf
    have hlog2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h2pow : (2 : ℝ) ^ (B * b) = Real.exp (Real.log 2 * (B * b : ℕ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) (B * b), Real.rpow_def_of_pos (by norm_num)]
    have hBb : (1 : ℝ) ≤ (B : ℝ) * b := by nlinarith
    have hcast : (((B * b : ℕ)) : ℝ) = (B : ℝ) * b := by push_cast; ring
    rw [hcardPat, h2pow, hcast]
    calc Real.exp (Real.log 2 * ((B : ℝ) * b)) * (1 - pr) ^ (Nval b B t m)
        ≤ Real.exp (Real.log 2 * ((B : ℝ) * b)) * Real.exp (-(pr * (Nval b B t m : ℕ))) := by
          rw [← hexpn]
          exact mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le
      _ = Real.exp (Real.log 2 * ((B : ℝ) * b) - pr * (Nval b B t m : ℕ)) := by
          rw [← Real.exp_add]; ring_nf
      _ < 1 := by
          rw [show (1 : ℝ) = Real.exp 0 from (Real.exp_zero).symm]
          refine Real.exp_lt_exp.mpr ?_
          nlinarith [hN, hpr0, hlog2, hBb]
  -- the families
  have hF : ∀ m, ∃ F : Finset (Mask b B), F ⊆ maskSpace b B (ellOf b) m ∧
      F.card ≤ Nval b B t m ∧ (m ∈ coverS b B t → ∀ P, ∃ ω ∈ F, ω ∈ Good m P) := by
    intro m
    by_cases hm : m ∈ coverS b B t
    · have hmB : m ≤ B := by
        have := (mem_filter.mp hm).1
        have := mem_range.mp this
        omega
      obtain ⟨F, h1, h2, h3⟩ := exists_mask_list (b := b) (B := B) (ℓ := ellOf b) (m := m)
        (N := Nval b B t m) (maskSpace_nonempty hmB hℓb) (Pat := Finset (Pos b B))
        (Good m) (hGsub m) (prval b B t m) (hprG m) (hunion m)
      exact ⟨F, h1, h2, fun _ => h3⟩
    · exact ⟨∅, empty_subset _, by simp, fun h => absurd h hm⟩
  choose F hF1 hF2 hF3 using hF
  refine ⟨F, ?_, ?_, ?_⟩
  · intro m ω hω
    exact maskSpace_exact (hF1 m hω)
  · intro P hP
    obtain ⟨hmS, -⟩ := hmP P hP
    obtain ⟨ω, hωF, hωG⟩ := hF3 (mP P) hmS P
    refine ⟨mP P, hmS, ω, hωF, ?_⟩
    have : Good (mP P) P = maskAvoid (ellOf b) (mP P) P := by
      simp [hGood, hP]
    rw [this, maskAvoid, mem_filter] at hωG
    exact hωG.2
  · intro m
    have h1 : ((F m).card : ℝ) ≤ ((Nval b B t m : ℕ) : ℝ) := by exact_mod_cast hF2 m
    exact h1.trans (Nval_le_exp (by omega) hB hln m)

end

end ReadPrice

end SelectiveLookup
