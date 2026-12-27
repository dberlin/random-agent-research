module

public import Thm2_PricesCore
public import Thm2_PricesScale

@[expose] public section

namespace SelectiveLookup.Thm2.Prices

open Finset Filter
open scoped Classical NNReal

noncomputable section

theorem scale4 {b B : ℕ} (C : Circuit b B 4) (a : PinIx C → ℝ≥0) (d : ℕ → ℝ≥0) (j₀ j₁ : ℕ) (hj : 1 ≤ j₀) (hjj : j₀ ≤ j₁)
    (κ₁ : ℝ) (hκ : 0 ≤ κ₁) :
    ∃ j ∈ Icc j₀ j₁, ∃ Hs : Finset ℕ, Hs ⊆ range (C.width 1) ∧ Hs.card ≤ 2 ^ j ∧
      ∑ e, clipped C a d Hs (κ₁ * 2 ^ j) e ≤
        2 / ((j₁ - j₀ + 1 : ℕ) : ℝ) * (κ₁ * total C a * 2 ^ (j₁ + 1) + (C.outWires 0 : ℝ) * (
          4 * Real.log (1 + 4 * κ₁ * upper C d / ((j₁ - j₀ + 1 : ℕ) : ℝ)))) := by
  have hdest : ∀ e i, dest C e = some i → i < C.width 1 := by
    intro e i h
    unfold dest at h
    by_cases h1 : (e.1 : ℕ) = 1
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact lt_of_lt_of_eq e.2.1.2 (congrArg C.width h1)
    · simp only [h1, ↓reduceIte, reduceCtorEq] at h
  obtain ⟨rk, hinj, j, hjT, hle⟩ := exists_scale (univ.filter fun e : PinIx C => e.src ≠ none)
    (C.width 1) a d (dest C) hdest j₀ j₁ hj hjj κ₁ hκ
  refine ⟨j, hjT, (range (C.width 1)).filter (fun g => rk g < 2 ^ j), filter_subset _ _, ?_, ?_⟩
  · have h := Finset.card_le_card_of_injOn (s := (range (C.width 1)).filter (fun g => rk g < 2 ^ j))
      (t := range (2 ^ j)) rk
      (fun g hg => Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2))
      (hinj.mono (fun x hx => Finset.mem_coe.2
        (Finset.filter_subset _ _ (Finset.mem_coe.1 hx))))
    rwa [Finset.card_range] at h
  · rw [Wires4.card_src] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold clipped cost
    have hdt : extra d ((range (C.width 1)).filter (fun g => rk g < 2 ^ j)) (dest C e) =
        dT d rk j (dest C e) := by
      cases he : dest C e with
      | none => rfl
      | some i =>
        by_cases hi : rk i < 2 ^ j
        · simp [extra, dT, hdest e i he, hi, not_le.2 hi]
        · simp [extra, dT, hi, not_lt.1 hi]
    rw [hdt]

theorem price_bound {A W R M bR J κ₁ K₁ β Y2 Mc1 η c₀ : ℝ} (hM : 0 < M) (hb : 1 ≤ bR)
    (hA : 0 ≤ A) (hW : 0 ≤ W) (hR : 0 ≤ R) (hβ : 0 < β) (hJ : β * bR ≤ J) (hK₁ : 0 < K₁)
    (hκ₁ : κ₁ = K₁ * bR / M) (hY2 : Y2 ≤ 2 * (M * Mc1)) (hMc1 : 0 ≤ Mc1)
    (hη : 0 ≤ η) (hc₀ : 0 ≤ c₀)
    (hyp : bR * Mc1 * A + W * Real.log (1 + R / M) ≤
      η * c₀ * β / (4096 * (2 * K₁ + 4 * (4 * K₁ / β + 1))) * M * bR) :
    2 / J * (κ₁ * A * Y2 + W * (4 * Real.log (1 + 4 * κ₁ * R / J))) ≤ η * c₀ * M / 2048 := by
  have hb0 : 0 < bR := by linarith
  have hJ0 : 0 < J := lt_of_lt_of_le (mul_pos hβ hb0) hJ
  have hx0 : 0 ≤ R / M := by positivity
  have hL0 : 0 ≤ Real.log (1 + R / M) := Real.log_nonneg (by linarith)
  have hκ0 : 0 ≤ κ₁ := by rw [hκ₁]; positivity
  have hK₃ : 1 ≤ 4 * K₁ / β + 1 := by
    have : 0 ≤ 4 * K₁ / β := by positivity
    linarith
  have hK₄ : 0 < 2 * K₁ + 4 * (4 * K₁ / β + 1) := by positivity
  have s1 : κ₁ * Y2 ≤ 2 * K₁ * (bR * Mc1) := by
    calc κ₁ * Y2 ≤ κ₁ * (2 * (M * Mc1)) := mul_le_mul_of_nonneg_left hY2 hκ0
      _ = 2 * K₁ * (bR * Mc1) := by
          rw [hκ₁]
          field_simp
  have s2 : 4 * κ₁ * R / J ≤ (4 * K₁ / β + 1) * (R / M) := by
    have h1 : bR / J ≤ 1 / β := by
      rw [div_le_div_iff₀ hJ0 hβ]
      linarith
    have h2 : 4 * κ₁ * R / J = 4 * K₁ * (R / M) * (bR / J) := by
      rw [hκ₁]
      field_simp
    have h3 : 4 * K₁ * (R / M) * (bR / J) ≤ 4 * K₁ * (R / M) * (1 / β) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : 4 * K₁ * (R / M) * (1 / β) = 4 * K₁ / β * (R / M) := by ring
    rw [h2]
    linarith
  have s3 : Real.log (1 + 4 * κ₁ * R / J) ≤ (4 * K₁ / β + 1) * Real.log (1 + R / M) := by
    have hpos : 0 < 1 + 4 * κ₁ * R / J := by
      have : 0 ≤ 4 * κ₁ * R / J := by positivity
      linarith
    have hbern := one_add_mul_self_le_rpow_one_add (s := R / M) (by linarith) hK₃
    calc Real.log (1 + 4 * κ₁ * R / J) ≤ Real.log ((1 + R / M) ^ (4 * K₁ / β + 1)) :=
          Real.log_le_log hpos (by linarith)
      _ = (4 * K₁ / β + 1) * Real.log (1 + R / M) := Real.log_rpow (by linarith) _
  have s5 : κ₁ * A * Y2 + W * (4 * Real.log (1 + 4 * κ₁ * R / J)) ≤ η * c₀ * β * M * bR / 4096 := by
    calc κ₁ * A * Y2 + W * (4 * Real.log (1 + 4 * κ₁ * R / J))
        ≤ (2 * K₁ + 4 * (4 * K₁ / β + 1)) * (bR * Mc1 * A + W * Real.log (1 + R / M)) := by
          have h5 : 0 ≤ (4 * K₁ / β + 1) * (bR * Mc1 * A) := by positivity
          have h6 : 0 ≤ K₁ * (W * Real.log (1 + R / M)) := by positivity
          linarith [mul_le_mul_of_nonneg_right s1 hA, mul_le_mul_of_nonneg_left s3 hW]
      _ ≤ (2 * K₁ + 4 * (4 * K₁ / β + 1)) *
            (η * c₀ * β / (4096 * (2 * K₁ + 4 * (4 * K₁ / β + 1))) * M * bR) :=
          mul_le_mul_of_nonneg_left hyp hK₄.le
      _ = η * c₀ * β * M * bR / 4096 := by
          field_simp
  have s6 : η * c₀ * β * M * bR / 4096 ≤ η * c₀ * M * J / 4096 := by
    have : η * c₀ * M * (β * bR) ≤ η * c₀ * M * J :=
      mul_le_mul_of_nonneg_left hJ (by positivity)
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hJ0]
  linarith

set_option maxHeartbeats 1800000 in
/-- Nonuniform depth-four lower bound, with no uniformity assumption on either price. -/
theorem nonuniform (a c c₀ C₀ : ℝ) (ha : 0 < a) (hac : a < c) (hc1 : c < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (q : ℕ) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (C : Circuit b B 4) (p : PinIx C → ℝ≥0) (d : ℕ → ℝ≥0), Valid C p d q →
        C.outputCost ≤ 1 / 16 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b * b ≤ b * ((2 : ℝ) ^ b) ^ (c - 1) * total C p +
          (C.outWires 0 : ℝ) * Real.log (1 + upper C d / 2 ^ b) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (a + c) / 2 := ⟨_, rfl⟩
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (c - a) / 4 := ⟨_, rfl⟩
  have hη0 : 0 < η := by linarith
  have hαη : a + η < α := by linarith
  have hαc : α < c := by linarith
  have hα0 : 0 < α := by linarith
  have hη1 : η < 1 := by linarith
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = (c - α) / 2 := ⟨_, rfl⟩
  have hβ0 : 0 < β := by linarith
  obtain ⟨k, hk⟩ : ∃ k : ℝ, k = 256 / c₀ := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk]; positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  obtain ⟨K₁, hK₁⟩ : ∃ K₁ : ℝ, K₁ = 96 * (C₀ * k) := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hlq : 0 ≤ Real.log (q + 2) := Real.log_nonneg (by linarith)
  have hev := (thm2_eventually a α η c₀ ha (by linarith) hη0 hαη hc₀).and
    ((d4n_eventually_pow_le (1 - c) (by linarith) k 1).and
    ((d4n_eventually_pow_le (1 - c) (by linarith) (1024 * (C₀ * k)) 0).and
    ((d4n_eventually_pow_le (1 - c) (by linarith)
      (32 * (1 + Real.log (q + 2) + 3 * (C₀ * k))) 1).and
    ((eventually_ge_atTop ⌈4 / (c - α)⌉₊).and (eventually_ge_atTop ⌈c₀ / 128⌉₊)))))
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨η * c₀ * β / (4096 * (2 * K₁ + 4 * (4 * K₁ / β + 1))), by positivity, b₀, ?_⟩
  intro b hb B hB1 hB2 C p d hv hL hcorr
  obtain ⟨⟨hb1, hN6, hf3, hf4, hf5⟩, hE1, hE2, hE3, hE4, hE5⟩ := hb₀ b hb
  by_contra hW
  rw [not_le] at hW
  rw [pow_one] at hE1 hE3
  rw [pow_zero, mul_one] at hE2
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hM1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hBpos : 0 < B := by
    have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
    exact_mod_cast this
  have hb4 : 4 ≤ (c - α) * b := by
    have h1 : 4 / (c - α) ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hE4)
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  have hb128 : c₀ ≤ 128 * b := by
    have h1 : c₀ / 128 ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hE5)
    linarith
  -- powers of `M`
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = ((2 : ℝ) ^ b) ^ c := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((2 : ℝ) ^ b) ^ (1 - c) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((2 : ℝ) ^ b) ^ α := ⟨_, rfl⟩
  rw [← hY] at hE1 hE2 hE3
  rw [← hA] at hf3 hf4
  have hMc1 : 1 ≤ Mc := by rw [hMc]; exact Real.one_le_rpow hM1 (by linarith)
  have hA0 : 0 < A := by rw [hA]; positivity
  have hsplit : Mc * Y = 2 ^ b := by
    rw [hMc, hY, thm2_rpow_split _ hM c 1, Real.rpow_one]
  -- the number `g`
  obtain ⟨g, hg1', hg2'⟩ := exists_pow_two (128 * b / c₀) (by
    rw [le_div_iff₀ hc₀]
    linarith)
  have hg1 : 128 * (b : ℝ) ≤ c₀ * 2 ^ g := by
    rw [div_le_iff₀ hc₀] at hg1'
    linarith
  have hg2 : (2 : ℝ) ^ g ≤ k * b := by
    refine hg2'.trans (le_of_eq ?_)
    rw [hk]
    ring
  -- the scales
  have hj₀1 : 1 ≤ ⌈α * b⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hj₀le : (⌈α * b⌉₊ : ℝ) ≤ α * b + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hj₁ge : c * b - 1 ≤ (⌊c * b⌋₊ : ℝ) := (Nat.sub_one_lt_floor _).le
  have hjj : ⌈α * b⌉₊ ≤ ⌊c * b⌋₊ := by
    have : (⌈α * b⌉₊ : ℝ) ≤ (⌊c * b⌋₊ : ℝ) := by linarith
    exact_mod_cast this
  have hJ : β * b ≤ ((⌊c * b⌋₊ - ⌈α * b⌉₊ + 1 : ℕ) : ℝ) := by
    rw [hβ]
    push_cast [Nat.cast_sub hjj]
    linarith
  have hκ₁0 : (0 : ℝ) ≤ K₁ * b / 2 ^ b := by positivity
  obtain ⟨j, hjT, Hs, hsub, hHs, hprice⟩ :=
    scale4 C p d ⌈α * b⌉₊ ⌊c * b⌋₊ hj₀1 hjj (K₁ * b / 2 ^ b) hκ₁0
  obtain ⟨hjlo, hjhi⟩ := Finset.mem_Icc.1 hjT
  have h2j0 : (0 : ℝ) < 2 ^ j := by positivity
  have h2j_hi : (2 : ℝ) ^ j ≤ Mc := by
    rw [hMc]
    exact (pow_le_pow_right₀ (by norm_num) hjhi).trans (thm2_two_pow_floor_le c (by linarith) b)
  have h2j_lo : A ≤ (2 : ℝ) ^ j := by
    refine le_trans ?_ (pow_le_pow_right₀ (by norm_num) hjlo)
    rw [hA, thm2_rpow_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)
  have hjg : j + g ≤ b := by
    have h1 : (2 : ℝ) ^ (j + g) ≤ 2 ^ b := by
      rw [pow_add, ← hsplit]
      exact mul_le_mul h2j_hi (hg2.trans hE1) (by positivity) (by linarith)
    exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
  obtain ⟨hμlo, hμhi⟩ := mu_bounds_scale (k := k) hb1 hjg hg1 hg2 hC₀.le hB1 hB2
  have hμ0 : (0 : ℝ) < (B : ℝ) / 2 ^ (b - j - g) := by positivity
  have hCk : 0 < C₀ * k := by positivity
  have hμA : c₀ * A / b ≤ (B : ℝ) / 2 ^ (b - j - g) := by
    have h1 : c₀ * A / b ≤ 128 * A := by
      rw [div_le_iff₀ hb0]
      have := mul_le_mul_of_nonneg_right hb128 hA0.le
      linarith
    linarith
  have hμMc : (B : ℝ) / 2 ^ (b - j - g) ≤ C₀ * k * Mc :=
    hμhi.trans (mul_le_mul_of_nonneg_left h2j_hi hCk.le)
  have hμM : (B : ℝ) / 2 ^ (b - j - g) ≤ 2 ^ b / 1024 := by
    have h1 : 1024 * (C₀ * k) * Mc ≤ Y * Mc := mul_le_mul_of_nonneg_right hE2 (by linarith)
    rw [mul_comm Y Mc, hsplit] at h1
    linarith
  obtain ⟨hμN, h5⟩ := thm2_mu_facts (R0 := (2 : ℝ) ^ ⌊η * b⌋₊)
    (E := ((2 : ℝ) ^ b) ^ η) hbR (by linarith) (by positivity)
    (thm2_two_pow_floor_le _ hη0.le b) hμA hf3 hf4
  -- the total price
  have hY2 : (2 : ℝ) ^ (⌊c * b⌋₊ + 1) ≤ 2 * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ (c - 1)) := by
    rw [Real.rpow_sub_one hM.ne', mul_div_cancel₀ _ hM.ne', pow_succ]
    have := thm2_two_pow_floor_le c (by linarith) b
    linarith
  have hP : ∑ e, clipped C p d Hs (K₁ * b / 2 ^ b * 2 ^ j) e ≤ η * c₀ * 2 ^ b / 2048 :=
    hprice.trans (price_bound (K₁ := K₁) (β := β) (Mc1 := ((2 : ℝ) ^ b) ^ (c - 1)) hM hbR
      (by unfold total; positivity) (Nat.cast_nonneg _) (by unfold upper; positivity) hβ0 hJ hK₁0 rfl hY2 (by positivity) hη0.le hc₀.le
      hW.le)
  have hsteps := thm2_steps hb1 hη0.le hB1 hP (show (1 : ℝ) ≤ ((2 : ℝ) ^ b) ^ a by linarith) hf5
  have hr₀ : ⌊η * b⌋₊ < b := (Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_left hb0 hη1)
  have hθ : 4 ≤ 2 * (7 / 8) * (2 : ℝ) ^ b / (3 * ((B : ℝ) / 2 ^ (b - j - g))) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcc : (0 : ℝ) < K₁ * b / 2 ^ b * 2 ^ j := by positivity
  have hNL : 3 * ((B : ℝ) / 2 ^ (b - j - g)) * b / (K₁ * b / 2 ^ b * 2 ^ j) ≤ 2 ^ b / 32 := by
    rw [div_le_iff₀ hcc]
    have e : (2 : ℝ) ^ b / 32 * (K₁ * b / 2 ^ b * 2 ^ j) = 3 * (C₀ * k * 2 ^ j) * (b) := by
      rw [hK₁]
      field_simp
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hμhi (show (0 : ℝ) ≤ b by positivity)
    linarith
  have hbud : 3 * ((B : ℝ) / 2 ^ (b - j - g)) * b / (K₁ * b / 2 ^ b * 2 ^ j)
      + (2 : ℝ) ^ j * Real.log 2 + 2 ^ b / 16 + Real.log (q + 2)
      + 3 * ((B : ℝ) / 2 ^ (b - j - g)) * b * Real.log 2 ≤ 2 ^ b / 8 := by
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h1 : (2 : ℝ) ^ j * Real.log 2 ≤ Mc :=
      (mul_le_mul_of_nonneg_left hl2 h2j0.le).trans (by rw [mul_one]; exact h2j_hi)
    have h2 : 3 * ((B : ℝ) / 2 ^ (b - j - g)) * b * Real.log 2 ≤ 3 * (C₀ * k) * (b * Mc) := by
      have h3 : (B : ℝ) / 2 ^ (b - j - g) * (b * Real.log 2) ≤ C₀ * k * Mc * (b * 1) :=
        mul_le_mul hμMc (mul_le_mul_of_nonneg_left hl2 hb0.le) (by positivity) (by positivity)
      linarith
    have h4 : Real.log (q + 2) ≤ Real.log (q + 2) * (b * Mc) :=
      le_mul_of_one_le_right hlq (one_le_mul_of_one_le_of_one_le hbR hMc1)
    have h5 : Mc ≤ b * Mc := le_mul_of_one_le_left (by linarith) hbR
    have h6 : 32 * (1 + Real.log (q + 2) + 3 * (C₀ * k)) * b * Mc ≤ Y * Mc :=
      mul_le_mul_of_nonneg_right hE3 (by linarith)
    rw [mul_comm Y Mc, hsplit] at h6
    linarith
  have hH : (hubTotal C (HubOf Hs) : ℝ) ≤ (2 : ℝ) ^ j := by
    have := (hubTotal_le C Hs).trans hHs
    exact_mod_cast this
  have hcore := price_core C hBpos (clipped C p d Hs (K₁ * b / 2 ^ b * 2 ^ j))
    (clipped_nonneg C p d Hs hcc.le) Hs (b - j - g) ⌊η * b⌋₊
    ⌊(1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32⌋₊ hr₀
    (δ := 1 / 8) (lam := 2) (m := 7 / 8) (D := 2 ^ b / 8)
    (P := ∑ e, clipped C p d Hs (K₁ * b / 2 ^ b * 2 ^ j) e)
    (H := (2 : ℝ) ^ j)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (Nat.floor_le (by positivity)) (thm2_hD b) hθ le_rfl hH
    (fun π R hload hF X hX => by
      obtain ⟨P, hcard, hmem⟩ := hv Hs hsub π X hX R
      refine ⟨P, hcard.trans (Real.exp_le_exp.2 ?_), hmem⟩
      have hs := (live_cost C p d Hs hcc π R hload).trans (div_le_div_of_nonneg_right hF hcc.le)
      have hh : (Hs.card : ℝ) ≤ (2 : ℝ) ^ j := by exact_mod_cast hHs
      linarith [mul_le_mul_of_nonneg_right hh hlog2.le, mul_le_mul_of_nonneg_right hF hlog2.le])
  have hlt := thm2_sum_lt (b := b)
    (t := ⌊(1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32⌋₊)
    (r₀ := ⌊η * b⌋₊) (μ := (B : ℝ) / 2 ^ (b - j - g))
    (N := ((2 : ℝ) ^ b) ^ a) (P := ∑ e, clipped C p d Hs (K₁ * b / 2 ^ b * 2 ^ j) e)
    (H := (2 : ℝ) ^ j) hN6 hμN hμM hsteps h5
    (by
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have := mul_le_mul_of_nonneg_left hl2 h2j0.le
      linarith)
  exact absurd (hcorr.trans hcore) (not_le.2 hlt)

end
end SelectiveLookup.Thm2.Prices

#print axioms SelectiveLookup.Thm2.Prices.scale4
#print axioms SelectiveLookup.Thm2.Prices.nonuniform
