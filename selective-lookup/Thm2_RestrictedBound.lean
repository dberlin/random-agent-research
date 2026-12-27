module

public import Thm2_Restricted

@[expose] public section
namespace SelectiveLookup.Thm2.Prices
open Finset Filter Real
open scoped Classical NNReal
noncomputable section

private theorem log_allowance (b k : ℕ) :
    log (((2:ℝ)^b)^k + 1) ≤ log 2 + k*b := by
  have hx : 1 ≤ ((2:ℝ)^b)^k := one_le_pow₀ (one_le_pow₀ (by norm_num))
  have h := Real.log_le_log (by positivity : 0 < ((2:ℝ)^b)^k + 1)
    (show ((2:ℝ)^b)^k + 1 ≤ 2 * ((2:ℝ)^b)^k by linarith)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at h
  have hl : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  linarith [mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ k*b by positivity)]

private theorem small_tail {N A k : ℝ} (hn : 1 ≤ N) (ha : 2*N ≤ A) (hk : A ≤ k) :
    exp (-A) + exp (-k) < exp (-N) := by
  have he : 2 * exp (-A) < exp (-N) := by
    rw [← lt_div_iff₀' (by norm_num : (0:ℝ) < 2), ← exp_log (by norm_num : (0:ℝ) < 2),
        ← Real.exp_sub, exp_lt_exp]
    linarith [Real.log_two_lt_d9]
  linarith [Real.exp_le_exp.mpr (neg_le_neg hk)]

set_option maxHeartbeats 3000000 in
/-- Only the successful transcripts at the tested dyadic scales need lists.
The exposure sequence is chosen before `q` and the balance constants. -/
theorem nonuniform_restricted (a c : ℝ) (ha : 0 < a) (hac : a < c) (hc1 : c < 1) :
    ∃ cutoff : ℕ → ℕ, ∀ c₀ : ℝ, 0 < c₀ → ∀ q : ℕ, 2 ≤ q →
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ, c₀ * 2 ^ b / b ≤ B →
      ∀ (C : Circuit b B 4) (p : PinIx C → ℝ≥0) (d : ℕ → ℝ≥0),
      (∀ j : ℕ, ((2:ℝ)^b)^((a+c)/2) ≤ 2^j → (2:ℝ)^j ≤ ((2:ℝ)^b)^c → 4 * 2^j ≤ B →
        Restricted C p d q (cutoff b) (2^j) (4 / lemma3Lambda * b / 2^b * 2^j)) →
      C.outputCost ≤ lemma3Lambda / 4 * 2^b → exp (-((2:ℝ)^b)^a) ≤ C.corr →
      κ * 2 ^ b * b ≤ b * ((2 : ℝ) ^ b) ^ (c - 1) * total C p +
        (C.outWires 0 : ℝ) * Real.log (1 + upper C d / 2 ^ b) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = (a + c) / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by linarith
  obtain ⟨γ,hγ,cutoff,thin⟩ := lemma4 α hα0 (by linarith)
  refine ⟨cutoff, ?_⟩
  intro c₀ hc₀ q hq
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 := log_nonneg hq1
  have hlam := lemma3Lambda_pos
  obtain ⟨K₁,hK₁⟩ : ∃ K₁, K₁ = 4 / lemma3Lambda := ⟨_,rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  obtain ⟨β,hβ⟩ : ∃ β : ℝ, β = (c - α) / 2 := ⟨_,rfl⟩
  have hβ0 : 0 < β := by linarith
  have hev := (thin c₀ hc₀ 1 one_pos).and ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop ⌈4 / (c - α)⌉₊).and
    ((d4n_eventually_pow_le (α-a) (by linarith) 2 0).and
    ((d4n_eventually_pow_le (1-c) (by linarith) (4/c₀) 1).and
      (d4n_eventually_pow_le (1-c) (by linarith) (4 * (3 + log q) / lemma3Lambda) 1)))))
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.1 hev
  refine ⟨γ*c₀*β/(4096 * (2*K₁ + 4*(4*K₁/β+1))), by positivity, b₀, ?_⟩
  intro b hb B hB1 C p d hv hL hcorr
  obtain ⟨ht,hb1,hE4,hEA,hEB,hED⟩ := hb₀ b hb
  rw [pow_zero,mul_one] at hEA
  rw [pow_one] at hEB hED
  by_contra hW
  rw [not_le] at hW
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hM1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hb4 : 4 ≤ (c - α) * b := by
    have h1 : 4 / (c - α) ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hE4)
    rw [div_le_iff₀ (by linarith)] at h1
    linarith
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℝ, Mc = ((2 : ℝ) ^ b) ^ c := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((2 : ℝ) ^ b) ^ (1 - c) := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = ((2 : ℝ) ^ b) ^ α := ⟨_, rfl⟩
  have hMc1 : 1 ≤ Mc := by rw [hMc]; exact Real.one_le_rpow hM1 (by linarith)
  have hsplit : Mc * Y = 2 ^ b := by
    rw [hMc, hY, thm2_rpow_split _ hM c 1, Real.rpow_one]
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
  have hY2 : (2 : ℝ) ^ (⌊c * b⌋₊ + 1) ≤ 2 * ((2 : ℝ) ^ b * ((2 : ℝ) ^ b) ^ (c - 1)) := by
    rw [Real.rpow_sub_one hM.ne', mul_div_cancel₀ _ hM.ne', pow_succ]
    have := thm2_two_pow_floor_le c (by linarith) b
    linarith
  have hP : ∑ e, clipped C p d Hs (K₁ * b / 2 ^ b * 2 ^ j) e ≤ γ * c₀ * 2 ^ b / 2048 :=
    hprice.trans (price_bound (K₁ := K₁) (β := β) (Mc1 := ((2 : ℝ) ^ b) ^ (c - 1)) hM hbR
      (by unfold total; positivity) (Nat.cast_nonneg _) (by unfold upper; positivity) hβ0 hJ hK₁0 rfl hY2 (by positivity) hγ.le hc₀.le
      hW.le)
  have hkB : 4 * 2^j ≤ B := by
    have hz := mul_le_mul_of_nonneg_left hEB (show 0 ≤ Mc by rw [hMc]; positivity)
    rw [← hY, hsplit] at hz
    field_simp at hz
    rw [div_le_iff₀ hb0] at hB1
    have h : (4:ℝ)*2^j ≤ B := by
      apply le_of_mul_le_mul_right _ hb0
      linarith [mul_le_mul_of_nonneg_right h2j_hi hb0.le]
    exact_mod_cast h
  have hbudget : (3 + log q) * ((2:ℝ)^j * b) ≤ lemma3Lambda * 2^b / 4 := by
    have hz := mul_le_mul_of_nonneg_left hED (show 0 ≤ Mc by rw [hMc]; positivity)
    rw [← hY, hsplit] at hz
    field_simp at hz
    have hs := mul_le_mul_of_nonneg_right h2j_hi (show 0 ≤ (3 + log q) * b by positivity)
    linarith
  have hj : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  have hjb : (2:ℝ)^j ≤ 2^j * b := le_mul_of_one_le_right h2j0.le hbR
  have hq' := le_mul_of_one_le_right hq0 (one_le_mul_of_one_le_of_one_le hj hbR)
  have hk : ((2^j:ℕ):ℝ) ≤ lemma3Lambda * 2^b := by push_cast; linarith
  have hl : (2:ℝ)^j * b / (K₁ * b / 2^b * 2^j) = lemma3Lambda / 4 * 2^b := by
    rw [hK₁]; field_simp
  have hlog : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hcert := hv j (by rwa [← hα, ← hA]) (by rwa [← hMc]) hkB
  rw [← hK₁] at hcert
  have hx := restricted_corr C p d (t := K₁ * b / 2^b * 2^j) (by positivity) hcert hsub hHs (by positivity) hk (by
    have hh := log_allowance b (2^j)
    push_cast at hh ⊢
    rw [hl]
    linarith [mul_le_mul_of_nonneg_left hlog h2j0.le])
  have hBmul := (div_le_iff₀ hb0).1 hB1
  have hprices := hP.trans (show γ * c₀ * 2^b / 2048 ≤ γ * B * b by
    linarith [mul_le_mul_of_nonneg_left hBmul hγ.le, show (0:ℝ) ≤ γ*c₀*2^b by positivity])
  have ht' := (ht B (2^j) hB1 (by push_cast; rwa [← hA]) hkB).2 C _
    (clipped_nonneg C p d Hs (by positivity)) hprices
  have hbad := ht'.2.2
  rw [neg_one_mul, ← hA] at hbad
  have hlarge : 2 * ((2:ℝ)^b)^a ≤ A := by
    rw [hA, ← thm2_rpow_split _ hM a α, mul_comm (2:ℝ) (((2:ℝ)^b)^a)]
    exact mul_le_mul_of_nonneg_left hEA (by positivity)
  exact (not_lt_of_ge (hcorr.trans (hx.trans (add_le_add hbad le_rfl))))
    (small_tail (Real.one_le_rpow hM1 ha.le) hlarge (by push_cast; exact h2j_lo))

#print axioms nonuniform_restricted
end
end SelectiveLookup.Thm2.Prices
