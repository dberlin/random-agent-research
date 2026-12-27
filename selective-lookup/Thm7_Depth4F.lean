module

public import Thm7_Core4F
public import Thm7_Num4F
public import Thm7_Prob

/-!
# Theorem 7 (iii): depth four with a fractional output budget

`theorem7Depth4Frac : Theorem7Depth4Frac` from `core4F` (the sunflower
restriction with exceptional probabilities) and the parameter choices of
`Thm7_Num4F`.

Constants (with `e₀ = η ln 2`, `Cw' = max Cw 1`, `Lq = ln (max 4 q)`):
`β = 1/2`, `lam, c₁` with `e^{-lam} = lam c₁ = e₀/16`, `m = 1 - c₁`,
`Γ = e₀/16`, `γ = F = e₀/1000`, `δ = e₀/100`,
`d₀ = ⌈1024 Cw' / (cρ δ c₀)⌉ + 1`, band constants `c_b = e₀/(24 d₀ Lq)` and
`Λ = 64 Cw' ln 2 / c₁`, `S = ⌈8 Cw' Lq / e₀⌉ + 1` scales `r_s = σ s` with
`σ = ⌈Λ / c_b⌉`, `R = 2^(σ S)`, final constant `c = γ² c₁ / (128 R)`.
At scale `s` the band of layer-1 degrees is `[⌈c_b A⌉, ⌈Λ A⌉)` with
`A = M 2^(r_s) / B`; a scale with band mass at most `W₁ / S` exists by
pigeonhole (`exists_band_le`).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset Filter
open scoped BigOperators Classical

noncomputable section

namespace Thm7

variable {b B : ℕ}

theorem card_expG_mul_le (C : Circuit b B 4) (T lo : ℕ) :
    (expG C T lo).card * T ≤ C.outWires 1 := by
  refine le_trans (Nat.mul_le_mul_right T (Finset.card_le_card fun g hg => ?_))
    (card_topHubs_mul_le C T)
  simp only [expG, topHubs, Finset.mem_filter] at hg ⊢
  exact ⟨hg.1, hg.2.1⟩

/-- Pigeonhole over disjoint bands. -/
theorem exists_band_le (C : Circuit b B 4) (S : ℕ) (hS : 0 < S) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ range S, ∀ s' ∈ range S, s < s' → hi s ≤ lo s') :
    ∃ s ∈ range S, bandMass C (lo s) (hi s) * S ≤ C.outWires 1 := by
  by_contra hcon
  push Not at hcon
  have h1 := sum_bandMass_le C (range S) lo hi h
  have h2 : ∑ _s ∈ range S, C.outWires 1 < ∑ s ∈ range S, bandMass C (lo s) (hi s) * S :=
    Finset.sum_lt_sum_of_nonempty ⟨0, by simp [hS]⟩ hcon
  rw [sum_const, card_range, smul_eq_mul, ← Finset.sum_mul] at h2
  have h3 := Nat.mul_le_mul_right S h1
  have h4 := lt_of_lt_of_le h2 h3
  rw [mul_comm] at h4
  exact lt_irrefl _ h4

theorem d4f_ev (K κ : ℝ) (hκ : 0 < κ) : ∀ᶠ b : ℕ in atTop, K ≤ κ * b := by
  filter_upwards [eventually_ge_atTop ⌈K / κ⌉₊] with b hb
  have h1 : K / κ ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hb)
  rw [div_le_iff₀ hκ] at h1
  linarith

theorem d4f_final (E1 E2 μ δ γ E7 N : ℝ)
    (h1 : E1 ≤ Real.exp (-(N + 3))) (h2 : E2 ≤ Real.exp (-(N + 3)))
    (h3 : N + 3 ≤ μ / 8) (hμ : 0 ≤ μ) (h5 : N + 3 ≤ δ * μ / 16)
    (h6 : N + 3 ≤ γ ^ 2 * μ / 64) (h7 : E7 ≤ -(N + 3)) :
    E1 + E2 + Real.exp (-μ / 8) + Real.exp (-μ) + Real.exp (-(δ * μ) / 16)
      + (Real.exp (-(γ ^ 2 * μ) / 32) + Real.exp (-(γ ^ 2 * μ) / 64)) + Real.exp E7
      ≤ Real.exp (-N) := by
  have hg : 0 ≤ γ ^ 2 * μ := mul_nonneg (sq_nonneg γ) hμ
  have e3 : Real.exp (-μ / 8) ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 (by linarith)
  have e4 : Real.exp (-μ) ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 (by linarith)
  have e5 : Real.exp (-(δ * μ) / 16) ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 (by linarith)
  have e6 : Real.exp (-(γ ^ 2 * μ) / 32) ≤ Real.exp (-(N + 3)) :=
    Real.exp_le_exp.2 (by linarith)
  have e6' : Real.exp (-(γ ^ 2 * μ) / 64) ≤ Real.exp (-(N + 3)) :=
    Real.exp_le_exp.2 (by linarith)
  have e7 : Real.exp E7 ≤ Real.exp (-(N + 3)) := Real.exp_le_exp.2 h7
  have hs : Real.exp (-(N + 3)) = Real.exp (-N) * Real.exp (-3) := by
    rw [← Real.exp_add]; congr 1; ring
  have h := d5n_exp_three
  have hN : 0 < Real.exp (-N) := Real.exp_pos _
  have h8 : Real.exp (-N) * Real.exp (-3) ≤ Real.exp (-N) * (1 / 8) :=
    mul_le_mul_of_nonneg_left h hN.le
  rw [hs] at h1 h2 e3 e4 e5 e6 e6' e7
  linarith

/-- `b^2 < 2^(2 ℓ + 2)` for `ℓ = log₂ b`. -/
theorem d4f_sq_le (b : ℕ) : (b : ℝ) ^ 2 ≤ 2 ^ (2 * Nat.log 2 b + 2) := by
  have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
  have h' : (b : ℝ) ≤ 2 ^ (Nat.log 2 b + 1) := by exact_mod_cast h.le
  calc (b : ℝ) ^ 2 ≤ (2 ^ (Nat.log 2 b + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) h' 2
    _ = 2 ^ (2 * Nat.log 2 b + 2) := by rw [← pow_mul]; ring_nf

end Thm7

open Thm7

universe uG

set_option maxHeartbeats 4000000 in
/-- **Theorem 7 (iii).** -/
theorem theorem7Depth4Frac : Theorem7Depth4Frac.{uG} := by
  intro Cw η c₀ C₀ hη hη1 hc₀ hC₀ q hq
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hl21 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
  obtain ⟨Cw', hCw'⟩ : ∃ x : ℝ, x = max Cw 1 := ⟨_, rfl⟩
  have hCw1 : 1 ≤ Cw' := hCw' ▸ le_max_right _ _
  have hCwle : Cw ≤ Cw' := hCw' ▸ le_max_left _ _
  obtain ⟨e₀, he₀⟩ : ∃ x : ℝ, x = η * Real.log 2 := ⟨_, rfl⟩
  have he0 : 0 < e₀ := by rw [he₀]; positivity
  have he1 : e₀ < 1 := by
    rw [he₀]; have := mul_lt_mul'' hη1 hl21 hη.le hl2.le
    linarith
  obtain ⟨lam, c₁, hlam1, hc10, hc11, hexp, hlc⟩ := d5n_consts η hη hη1
  rw [← he₀] at hexp hlc
  obtain ⟨cρ, hcρ0, hcρ1, hρ⟩ := d5n_rho
  obtain ⟨Lq, hLq⟩ : ∃ x : ℝ, x = Real.log ((max 4 q : ℕ) : ℝ) := ⟨_, rfl⟩
  have hLq1 : 1 ≤ Lq := by
    rw [hLq]
    have h4 : (4 : ℝ) ≤ ((max 4 q : ℕ) : ℝ) := by exact_mod_cast le_max_left 4 q
    have he : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
    exact ((Real.lt_log_iff_exp_lt (by linarith)).2 (he.trans_le h4)).le
  have hl2Lq : Real.log 2 ≤ Lq := by linarith
  obtain ⟨γ, hγ⟩ : ∃ x : ℝ, x = e₀ / 1000 := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ x : ℝ, x = e₀ / 100 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ x : ℝ, x = e₀ / 1000 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ x : ℝ, x = 1 - c₁ := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hF0 : 0 < F := by rw [hF]; positivity
  have hγ1 : γ ≤ 1 := by rw [hγ]; linarith
  have hγδ : γ ^ 2 ≤ δ := by
    have : γ ^ 2 ≤ γ := by nlinarith
    linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  have hm0 : 0 < m := by rw [hm]; linarith
  have hm1 : m ≤ 1 := by rw [hm]; linarith
  have hlogm : Real.log m ≤ -c₁ := by
    have := Real.log_le_sub_one_of_pos hm0; rw [hm] at this ⊢; linarith
  have hlam0 : 0 < lam := by linarith
  have hlm : 0 < lam * m := mul_pos hlam0 hm0
  have hk : 0 < cρ * δ * c₀ := by positivity
  obtain ⟨d₀, hd₀⟩ : ∃ n : ℕ, n = ⌈1024 * Cw' / (cρ * δ * c₀)⌉₊ + 1 := ⟨_, rfl⟩
  have hd₀1 : 1 ≤ d₀ := by omega
  have hd₀R : 1024 * Cw' ≤ cρ * δ * c₀ * d₀ := by
    have h1 : 1024 * Cw' / (cρ * δ * c₀) ≤ d₀ := by
      rw [hd₀]; push_cast; linarith [Nat.le_ceil (1024 * Cw' / (cρ * δ * c₀))]
    rw [div_le_iff₀ hk] at h1; linarith
  have hd₀pos : (0 : ℝ) < d₀ := by exact_mod_cast hd₀1
  obtain ⟨cb, hcb⟩ : ∃ x : ℝ, x = e₀ / (24 * d₀ * Lq) := ⟨_, rfl⟩
  have hcb0 : 0 < cb := by rw [hcb]; positivity
  have hcbd : 3 * cb * d₀ * Lq = e₀ / 8 := by rw [hcb]; field_simp; ring
  obtain ⟨Λ, hΛ⟩ : ∃ x : ℝ, x = 64 * Cw' * Real.log 2 / c₁ := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; positivity
  have hΛc : Cw' * Real.log 2 = c₁ * Λ / 64 := by rw [hΛ]; field_simp
  obtain ⟨S, hS⟩ : ∃ n : ℕ, n = ⌈8 * Cw' * Lq / e₀⌉₊ + 1 := ⟨_, rfl⟩
  have hS0 : 0 < S := by omega
  have hSR : 8 * Cw' * Lq ≤ e₀ * S := by
    have h1 : 8 * Cw' * Lq / e₀ ≤ S := by
      rw [hS]; push_cast; linarith [Nat.le_ceil (8 * Cw' * Lq / e₀)]
    rw [div_le_iff₀ he0] at h1; linarith
  obtain ⟨σ, hσ⟩ : ∃ n : ℕ, n = ⌈Λ / cb⌉₊ := ⟨_, rfl⟩
  have hσΛ : Λ ≤ cb * 2 ^ σ := by
    have h1 : Λ / cb ≤ σ := by rw [hσ]; exact Nat.le_ceil _
    have h2 : (σ : ℝ) ≤ 2 ^ σ := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [div_le_iff₀ hcb0] at h1; nlinarith
  obtain ⟨R, hR⟩ : ∃ x : ℝ, x = 2 ^ (σ * S) := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := by rw [hR]; exact one_le_pow₀ (by norm_num)
  have hR0 : 0 < R := by linarith
  obtain ⟨K₁, hK₁⟩ : ∃ x : ℝ, x = 128 * Cw' * R * Real.log 2 / (c₀ * c₁) := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  obtain ⟨K₂, hK₂⟩ : ∃ x : ℝ, x = 240 * d₀ * Lq * C₀ / e₀ := ⟨_, rfl⟩
  have hK₂0 : 0 ≤ K₂ := by rw [hK₂]; positivity
  obtain ⟨c, hc⟩ : ∃ x : ℝ, x = γ ^ 2 * c₁ / (128 * R) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  obtain ⟨n₀, hn₀⟩ := n4f_sel d₀ hd₀1 F K₁ K₂ hF0 hK₂0
  obtain ⟨b₁, hb₁⟩ := eventually_atTop.1
    ((eventually_ge_atTop 4).and
    ((d4n_eventually_pow_le 1 one_pos 1 3).and
    ((d4f_ev (12 * C₀) (lam * m) hlm).and
    ((d4f_ev (18 * C₀ * Real.log 2 * (1 + 2 / (lam * m)) * 32) (c₁ * (lam * m))
        (by positivity)).and
    ((d4f_ev (8 * R * 1200 ^ 2) (c₀ * e₀ ^ 2) (by positivity)).and
    ((d4f_ev 3072 δ hδ0).and
    ((d4f_ev (2048 * c * C₀) (cρ * δ * c₀) hk).and
    ((d4f_ev 8192 (cρ * δ * c₀) hk).and
    ((d4f_ev 3 (c * c₀) (by positivity)).and
    ((d4f_ev 1 c₀ hc₀).and
    (d4f_ev (16 * Real.log (q + 2)) e₀ he0)))))))))))
  refine ⟨c, hc0, max b₁ (2 ^ (n₀ * (d₀ + 2))), ?_⟩
  intro b hb B hB1 hB2 G _ u v Cf w hWF hGq hW hL
  obtain ⟨C4, Cb3, C3, C4', C5, C6, C7, C8, C9, C10, C11⟩ := hb₁ b (le_of_max_le_left hb)
  rw [one_mul, Real.rpow_one] at Cb3
  set C := Cf w with hCdef
  have hb0 : b ≠ 0 := by omega
  have hbR : (4 : ℝ) ≤ b := by exact_mod_cast C4
  have hbpos : (0 : ℝ) < b := by linarith
  set M : ℝ := (2 : ℝ) ^ b with hM
  have hMpos : 0 < M := by positivity
  have hb3 : (b : ℝ) ^ 2 * b = (b : ℝ) ^ 3 := by ring
  have hbb : (b : ℝ) ≤ (b : ℝ) ^ 2 * b := by
    have : (1 : ℝ) ≤ (b : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  have hMb : (b : ℝ) ≤ M := by linarith
  have hBlo : c₀ * M / b ≤ B := hB1
  have hBhi : (B : ℝ) ≤ C₀ * M / b := hB2
  have hBb : c₀ * M ≤ B * b := by rwa [div_le_iff₀ hbpos] at hBlo
  have hBb' : (B : ℝ) * b ≤ C₀ * M := by rwa [le_div_iff₀ hbpos] at hBhi
  have hBb2 : c₀ * (b : ℝ) ^ 2 ≤ B := by
    have h1 : c₀ * (b : ℝ) ^ 2 * b ≤ B * b := by
      have := mul_le_mul_of_nonneg_left Cb3 hc₀.le
      linarith
    exact le_of_mul_le_mul_right h1 hbpos
  have hBR : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hBb2
  have hBpos : 0 < B := by exact_mod_cast hBR
  have hBgeb : (b : ℝ) ≤ B := by
    have h1 : (b : ℝ) ≤ c₀ * b * b := by nlinarith
    have : c₀ * (b : ℝ) * b = c₀ * (b : ℝ) ^ 2 := by ring
    linarith
  -- logarithmic parameters
  obtain ⟨ℓ, hℓdef⟩ : ∃ x : ℕ, x = Nat.log 2 b := ⟨_, rfl⟩
  have h2ℓ : 2 ^ ℓ ≤ b := hℓdef ▸ Nat.pow_log_le_self 2 hb0
  have h2ℓR : (2 : ℝ) ^ ℓ ≤ b := by exact_mod_cast h2ℓ
  have hℓ0 : n₀ * (d₀ + 2) ≤ ℓ :=
    hℓdef ▸ Nat.le_log_of_pow_le (by norm_num) (le_of_max_le_right hb)
  have hsqℓ : (b : ℝ) ^ 2 ≤ 2 ^ (2 * ℓ + 2) := hℓdef ▸ d4f_sq_le b
  have hbℓ : (b : ℝ) ≤ 2 ^ (ℓ + 1) := by
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) b
    rw [← hℓdef] at this
    exact_mod_cast this.le
  obtain ⟨n, hn⟩ : ∃ x : ℕ, x = ℓ / (d₀ + 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ x : ℕ, x = n / (4 * d₀) := ⟨_, rfl⟩
  obtain ⟨hsf8, hNp2, huNp, hu04, hg1, hFok, hlight⟩ := hn₀ ℓ n g hℓ0 hn hg
  obtain ⟨T, hT⟩ : ∃ x : ℕ, x = ⌈K₁⌉₊ * 2 ^ (ℓ + 1 - g) := ⟨_, rfl⟩
  rw [← hT] at hlight
  obtain ⟨Q, hQ⟩ : ∃ x : ℕ, x = 2 ^ g - 1 := ⟨_, rfl⟩
  have hQ1 : Q + 1 = 2 ^ g := by rw [hQ]; exact Nat.sub_add_cancel Nat.one_le_two_pow
  rw [← hQ1] at hFok
  have hQpos : (0 : ℝ) < ((Q + 1 : ℕ) : ℝ) := by positivity
  have hTQ : K₁ * b ≤ (T : ℝ) * ((Q + 1 : ℕ) : ℝ) := by
    rw [hQ1, hT]; push_cast
    calc K₁ * b ≤ ⌈K₁⌉₊ * 2 ^ (ℓ + 1) :=
          mul_le_mul (Nat.le_ceil _) hbℓ hbpos.le (Nat.cast_nonneg _)
      _ = ⌈K₁⌉₊ * 2 ^ (ℓ + 1 - g) * 2 ^ g := by
          rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hg1]
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  -- the scales
  obtain ⟨A, hA⟩ : ∃ f : ℕ → ℝ, f = fun s => M * 2 ^ (σ * s) / B := ⟨_, rfl⟩
  have hA0 : ∀ s, 0 < A s := fun s => by rw [hA]; positivity
  obtain ⟨lo, hlo⟩ : ∃ f : ℕ → ℕ, f = fun s => ⌈cb * A s⌉₊ := ⟨_, rfl⟩
  obtain ⟨hi, hhi⟩ : ∃ f : ℕ → ℕ, f = fun s => ⌈Λ * A s⌉₊ := ⟨_, rfl⟩
  have hdis : ∀ s ∈ range S, ∀ s' ∈ range S, s < s' → hi s ≤ lo s' := by
    intro s _ s' _ hss
    rw [hhi, hlo]
    apply Nat.ceil_le_ceil
    have h1 : A s * 2 ^ σ ≤ A s' := by
      rw [hA]
      simp only
      rw [div_mul_eq_mul_div, mul_assoc, ← pow_add]
      apply div_le_div_of_nonneg_right _ hBR.le
      apply mul_le_mul_of_nonneg_left _ hMpos.le
      apply pow_le_pow_right₀ (by norm_num)
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left σ hss
    calc Λ * A s ≤ cb * 2 ^ σ * A s := mul_le_mul_of_nonneg_right hσΛ (hA0 s).le
      _ = cb * (A s * 2 ^ σ) := by ring
      _ ≤ cb * A s' := mul_le_mul_of_nonneg_left h1 hcb0.le
  obtain ⟨s, hsS, hband⟩ := exists_band_le C S hS0 lo hi hdis
  obtain ⟨r, hr⟩ : ∃ x : ℕ, x = σ * s := ⟨_, rfl⟩
  have hrR : (2 : ℝ) ^ r ≤ R := by
    rw [hR, hr]
    apply pow_le_pow_right₀ (by norm_num)
    exact Nat.mul_le_mul_left σ (Finset.mem_range.1 hsS).le
  have hr1 : (1 : ℝ) ≤ 2 ^ r := one_le_pow₀ (by norm_num)
  set μ : ℝ := (B : ℝ) / 2 ^ r with hμ
  have hμB : μ ≤ B := div_le_self hBR.le hr1
  obtain ⟨Y, hY⟩ : ∃ x : ℝ, x = (B : ℝ) / R := ⟨_, rfl⟩
  have hYμ : Y ≤ μ := by rw [hY]; exact div_le_div_of_nonneg_left hBR.le (by positivity) hrR
  have hY0 : 0 < Y := by rw [hY]; positivity
  have hμ0 : 0 < μ := by positivity
  have hAs : A s * μ = M := by
    rw [hA]; simp only; rw [← hr, hμ]; field_simp
  have hlos : ((lo s : ℕ) : ℝ) ≤ cb * A s + 1 := by
    rw [hlo]; exact (Nat.ceil_lt_add_one (by have := hA0 s; positivity)).le
  have hhis : Λ * A s ≤ ((hi s : ℕ) : ℝ) := by rw [hhi]; exact Nat.le_ceil _
  have hhipos : 0 < hi s := by rw [hhi]; exact Nat.ceil_pos.2 (mul_pos hΛ0 (hA0 s))
  have hhiR : (0 : ℝ) < ((hi s : ℕ) : ℝ) := by exact_mod_cast hhipos
  -- wires
  have hwadd := Wires4.outWires_add C
  have hWc : (C.wires : ℝ) ≤ Cw' * M := by
    have := mul_le_mul_of_nonneg_right hCwle hMpos.le
    linarith
  have hW1 : (C.outWires 1 : ℝ) ≤ Cw' * M := by
    have : (C.outWires 1 : ℝ) ≤ C.wires := by exact_mod_cast (by omega : C.outWires 1 ≤ C.wires)
    linarith
  have hW0 : (C.outWires 0 : ℝ) ≤ Cw' * M := by
    have : (C.outWires 0 : ℝ) ≤ C.wires := by exact_mod_cast (by omega : C.outWires 0 ≤ C.wires)
    linarith
  -- the selector parameters
  obtain ⟨V, hV⟩ : ∃ x : ℕ, x = b / 4 + 1 - b / 8 := ⟨_, rfl⟩
  have hV1 : 1 ≤ V := by omega
  have hVb : (b : ℝ) ≤ 8 * V := by exact_mod_cast (by omega : b ≤ 8 * V)
  have hV0 : (0 : ℝ) < V := by exact_mod_cast hV1
  obtain ⟨nd, hnd⟩ : ∃ x : ℕ, x = ⌊δ * B / 64⌋₊ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ x : ℕ, x = ⌊δ * B * (V : ℝ) / 64⌋₊ := ⟨_, rfl⟩
  have hnd1 : (nd : ℝ) ≤ δ * B / 64 := by rw [hnd]; exact Nat.floor_le (by positivity)
  have hnd2 : δ * B / 64 - 1 ≤ nd := by rw [hnd]; linarith [Nat.lt_floor_add_one (δ * B / 64)]
  have ht1 : (t : ℝ) ≤ δ * B * V / 64 := by rw [ht]; exact Nat.floor_le (by positivity)
  have ht2 : δ * B * V / 64 - 1 ≤ t := by rw [ht]; linarith [Nat.lt_floor_add_one (δ * B * V / 64)]
  have hdef : (nd : ℝ) + (t : ℝ) / ((b / 4 + 1 - b / 8 : ℕ) : ℝ) ≤ δ * B / 32 := by
    rw [← hV]
    have : (t : ℝ) / V ≤ δ * B / 64 := by
      rw [div_le_iff₀ hV0]; linarith
    linarith
  -- the sunflower selector
  have hsf : d₀.factorial * (2 ^ n) ^ (d₀ + 1) < b / 8 :=
    Nat.lt_of_succ_le ((Nat.le_div_iff_mul_le (by norm_num)).2 (hsf8.trans h2ℓ))
  have hu0v : 2 * ℓ + 2 ≤ b / 4 := (Nat.le_div_iff_mul_le (by norm_num)).2 (hu04.trans h2ℓ)
  have huv : b / 8 ≤ b / 4 := Nat.div_le_div_left (by norm_num) (by norm_num)
  -- the hubs
  have hhub : hubB C ⟨d₀, T, lo s, 2 ^ n, 2 * ℓ + 2, Q, F⟩ (hi s) * Real.log 2 ≤ c₁ * μ / 32 := by
    unfold hubB
    simp only
    have hE := card_expG_mul_le C T (lo s)
    have hE' : ((expG C T (lo s)).card : ℝ) * T ≤ C.outWires 1 := by exact_mod_cast hE
    have hK₁b : 0 < K₁ * b := by positivity
    have h1 : ((expG C T (lo s)).card : ℝ) / ((Q + 1 : ℕ) : ℝ) ≤ Cw' * M / (K₁ * b) := by
      rw [div_le_div_iff₀ hQpos hK₁b]
      have hc0 : (0 : ℝ) ≤ (expG C T (lo s)).card := Nat.cast_nonneg _
      calc ((expG C T (lo s)).card : ℝ) * (K₁ * b)
          ≤ ((expG C T (lo s)).card : ℝ) * (T * ((Q + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hTQ hc0
        _ = ((expG C T (lo s)).card : ℝ) * T * ((Q + 1 : ℕ) : ℝ) := by ring
        _ ≤ Cw' * M * ((Q + 1 : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (hE'.trans hW1) hQpos.le
    have h1' : Cw' * M / (K₁ * b) * Real.log 2 = c₁ * (c₀ * M / b) / (128 * R) := by
      rw [hK₁]; field_simp
    have h1'' : c₁ * (c₀ * M / b) / (128 * R) ≤ c₁ * μ / 128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : c₀ * M / b ≤ μ * R := by
        have h' : (B : ℝ) ≤ μ * R := by
          have := hYμ; rw [hY, div_le_iff₀ hR0] at this; exact this
        linarith
      have := mul_le_mul_of_nonneg_left this hc10.le
      linarith only [this]
    have h2 : (C.outWires 1 : ℝ) / ((hi s : ℕ) : ℝ) ≤ Cw' * μ / Λ := by
      rw [div_le_iff₀ hhiR]
      have h3 : Cw' * μ / Λ * (Λ * A s) = Cw' * M := by rw [← hAs]; field_simp
      have h4 : Cw' * μ / Λ * (Λ * A s) ≤ Cw' * μ / Λ * ((hi s : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hhis (by positivity)
      linarith
    have h2' : Cw' * μ / Λ * Real.log 2 = c₁ * μ / 64 := by
      rw [div_mul_eq_mul_div, mul_right_comm, hΛc]; field_simp
    have e1 := mul_le_mul_of_nonneg_right h1 hl2.le
    have e2 := mul_le_mul_of_nonneg_right h2 hl2.le
    have e3 := e1.trans (h1'.le.trans h1'')
    calc _ = 2 * (((expG C T (lo s)).card : ℝ) / ((Q + 1 : ℕ) : ℝ) * Real.log 2)
          + (C.outWires 1 : ℝ) / ((hi s : ℕ) : ℝ) * Real.log 2 := by ring
      _ ≤ 2 * (c₁ * μ / 128) + c₁ * μ / 64 := by linarith only [e3, e2, h2']
      _ = c₁ * μ / 32 := by ring
  -- the cube exponent
  have hμb : μ * b ≤ C₀ * M := le_trans (mul_le_mul_of_nonneg_right hμB hbpos.le) hBb'
  have hquad : 18 * μ ^ 2 * Real.log 2 / (lam * m * M) * (1 + 2 / (lam * m)) ≤ c₁ * μ / 32 := by
    have hK : 0 < 1 + 2 / (lam * m) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have s1 := mul_le_mul_of_nonneg_right C4' (by positivity : (0 : ℝ) ≤ μ * M)
    have s2 := mul_le_mul_of_nonneg_left hμb
      (by positivity : (0 : ℝ) ≤ 18 * 32 * Real.log 2 * (1 + 2 / (lam * m)) * μ)
    have s3 : 18 * 32 * Real.log 2 * (1 + 2 / (lam * m)) * μ ^ 2 * b ≤
        c₁ * (lam * m) * μ * M * b := by linarith only [s1, s2]
    have s4 : 18 * 32 * Real.log 2 * (1 + 2 / (lam * m)) * μ ^ 2 ≤ c₁ * (lam * m) * μ * M :=
      le_of_mul_le_mul_right s3 hbpos
    linarith only [s4]
  have hE7 : hubB C ⟨d₀, T, lo s, 2 ^ n, 2 * ℓ + 2, Q, F⟩ (hi s) * Real.log 2
      + μ / 8 * Real.log m
      + 18 * μ ^ 2 * Real.log 2 / (lam * m * M) * (1 + 2 / (lam * m)) ≤ -(c₁ * μ / 16) := by
    have := mul_le_mul_of_nonneg_left hlogm (by positivity : (0 : ℝ) ≤ μ / 8)
    linarith only [this, hhub, hquad]
  -- the pooled law
  have hX : M / (μ / 8 * 2 ^ (2 * ℓ + 2)) ≤ (e₀ / 1200) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have hBRμ : (B : ℝ) ≤ μ * R := by
      have := hYμ; rw [hY, div_le_iff₀ hR0] at this; exact this
    have s1 : (B : ℝ) * b * b ≤ μ * R * 2 ^ (2 * ℓ + 2) := by
      have h1 : (B : ℝ) * b * b = B * (b : ℝ) ^ 2 := by ring
      rw [h1, mul_assoc μ]
      have := mul_le_mul hBRμ hsqℓ (by positivity) (by positivity)
      linarith only [this]
    have s3 : c₀ * M * b ≤ B * b * b := mul_le_mul_of_nonneg_right hBb hbpos.le
    have s4 : 8 * R * 1200 ^ 2 * M ≤ c₀ * e₀ ^ 2 * b * M := mul_le_mul_of_nonneg_right C5 hMpos.le
    have s5 : c₀ * e₀ ^ 2 * b * M ≤ e₀ ^ 2 * (μ * R * 2 ^ (2 * ℓ + 2)) := by
      have := mul_le_mul_of_nonneg_left (s3.trans s1) (sq_nonneg e₀)
      linarith only [this]
    have s6 : 8 * 1200 ^ 2 * M * R ≤ e₀ ^ 2 * (μ * 2 ^ (2 * ℓ + 2)) * R := by
      linarith only [s4, s5]
    have s7 := le_of_mul_le_mul_right s6 hR0
    linarith only [s7]
  have hsqrt : Real.sqrt (M / (μ / 8 * 2 ^ (2 * ℓ + 2))) ≤ e₀ / 1200 := by
    calc Real.sqrt (M / (μ / 8 * 2 ^ (2 * ℓ + 2))) ≤ Real.sqrt ((e₀ / 1200) ^ 2) :=
          Real.sqrt_le_sqrt hX
      _ = e₀ / 1200 := Real.sqrt_sq (by positivity)
  have hΓ : 25 * γ + 2 * δ + 2 * (4 * F) + 6 * Real.sqrt (M / (μ / 8 * 2 ^ (2 * ℓ + 2)))
      ≤ e₀ / 16 := by
    rw [hγ, hδ, hF]; linarith only [hsqrt, he0]
  obtain ⟨D, hDdef⟩ : ∃ x : ℝ, x = M * Real.log 2 * (1 - η / 4) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by rw [hDdef]; have : 0 < 1 - η / 4 := by linarith
                         positivity
  have hD : D ≤ M * (Real.log 2 - (Real.exp (-2 * lam * (1 - 1 / 2)) + e₀ / 16 / (1 / 2))
      - lam * (1 - m)) := by
    have e1 : -2 * lam * (1 - 1 / 2 : ℝ) = -lam := by ring
    have e2 : lam * (1 - m) = e₀ / 16 := by rw [hm, ← hlc]; ring
    rw [e1, hexp, e2, hDdef, he₀]; apply le_of_eq; ring
  have hθ : 4 ≤ lam * m * M / (3 * μ) := by
    apply d4n_theta lam m M μ hμ0
    have h1 : C₀ * M ≤ lam * m / 12 * M * b := by
      have := mul_le_mul_of_nonneg_right C3 hMpos.le
      linarith only [this]
    have h2 : μ * b ≤ lam * m / 12 * M * b := hμb.trans h1
    exact le_of_mul_le_mul_right h2 hbpos
  -- the path budget
  have hLqe : Real.log ((max 4 q : ℕ) : ℝ) = Lq := hLq.symm
  have hU1 : (1 : ℝ) ≤ ((2 * ℓ + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * ℓ + 2)
  set U : ℝ := ((2 * ℓ + 2 : ℕ) : ℝ) with hU
  have hUR : U = 2 * (ℓ : ℝ) + 2 := by rw [hU]; push_cast; ring
  set Z : ℝ := (1 + (T : ℝ)) * U * (3 * μ) with hZ
  have hd₀Lq : 1 ≤ (d₀ : ℝ) * Lq := by
    have : (1 : ℝ) ≤ d₀ := by exact_mod_cast hd₀1
    exact one_le_mul_of_one_le_of_one_le this hLq1
  have hWZ : U * (3 * μ) ≤ Z := by
    have : 0 ≤ (T : ℝ) * (U * (3 * μ)) := by positivity
    rw [hZ]; linarith only [this]
  have h3μZ : 3 * μ ≤ Z := by
    have := mul_le_mul_of_nonneg_right hU1 (by positivity : (0 : ℝ) ≤ 3 * μ)
    linarith only [this, hWZ]
  have hZ0 : 0 ≤ Z := by positivity
  have hZd : Z ≤ (d₀ : ℝ) * Lq * Z := le_mul_of_one_le_left hZ0 hd₀Lq
  have bb1 : (d₀ : ℝ) * U * (3 * μ) * Real.log 2 ≤ d₀ * Lq * Z := by
    have h1 : U * (3 * μ) * Real.log 2 ≤ Z * Lq :=
      mul_le_mul hWZ hl2Lq hl2.le hZ0
    have := mul_le_mul_of_nonneg_left h1 hd₀pos.le
    linarith only [this]
  have bb3 : ((lo s : ℕ) : ℝ) * (d₀ * (3 * μ)) * Lq ≤ e₀ * M / 8 + d₀ * Lq * Z := by
    have h0 : (0 : ℝ) ≤ d₀ * (3 * μ) * Lq := by positivity
    have h1 := mul_le_mul_of_nonneg_right hlos h0
    have h2 : (cb * A s + 1) * (d₀ * (3 * μ) * Lq) =
        (3 * cb * d₀ * Lq) * (A s * μ) + d₀ * Lq * (3 * μ) := by ring
    rw [hcbd, hAs] at h2
    have h3 := mul_le_mul_of_nonneg_left h3μZ (by positivity : (0 : ℝ) ≤ d₀ * Lq)
    linarith only [h1, h2, h3]
  have bb4 : (bandMass C (lo s) (hi s) : ℝ) * Lq ≤ e₀ * M / 8 := by
    have h1 : (bandMass C (lo s) (hi s) : ℝ) * S ≤ Cw' * M :=
      le_trans (by exact_mod_cast hband) hW1
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 8 * Lq)
    have h3 := mul_le_mul_of_nonneg_right hSR hMpos.le
    have h4 : (bandMass C (lo s) (hi s) : ℝ) * Lq * 8 * S ≤ e₀ * M * S := by
      linarith only [h2, h3]
    have hS' : (0 : ℝ) < S := by exact_mod_cast hS0
    have h5 : (bandMass C (lo s) (hi s) : ℝ) * Lq * 8 ≤ e₀ * M :=
      le_of_mul_le_mul_right h4 hS'
    linarith only [h5]
  have bb5 : hubB C ⟨d₀, T, lo s, 2 ^ n, 2 * ℓ + 2, Q, F⟩ (hi s) * Real.log 2 ≤ d₀ * Lq * Z := by
    have : c₁ * μ / 32 ≤ μ := by
      have := mul_le_mul_of_nonneg_right hc11.le hμ0.le
      linarith only [this, hμ0]
    linarith only [this, hhub, h3μZ, hZd, hμ0]
  have bb6 : Real.log ((q : ℝ) + 2) ≤ e₀ * M / 16 := by
    have := mul_le_mul_of_nonneg_left hMb he0.le
    linarith only [this, C11]
  have bb7 : U * (3 * μ) * Real.log 2 ≤ d₀ * Lq * Z := by
    have h1 : U * (3 * μ) * Real.log 2 ≤ Z * 1 :=
      mul_le_mul hWZ hl21.le hl2.le hZ0
    linarith only [h1, hZd]
  have bb8 : 5 * (d₀ * Lq * Z) ≤ e₀ * M / 16 := by
    have hY' : (0 : ℝ) ≤ (1 + (T : ℝ)) * U := by positivity
    have hl : (1 + (T : ℝ)) * U * K₂ ≤ b := by
      rw [hUR]; linarith only [hlight, h2ℓR]
    have s2 := mul_le_mul_of_nonneg_left hμb
      (by positivity : (0 : ℝ) ≤ 15 * d₀ * Lq * ((1 + (T : ℝ)) * U))
    have s3 : 15 * d₀ * Lq * C₀ = e₀ / 16 * K₂ := by rw [hK₂]; field_simp; ring
    have s4 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ e₀ / 16 * M)
    have s5 : 5 * (d₀ * Lq * Z) * b ≤ e₀ * M / 16 * b := by
      have e1 : 5 * (d₀ * Lq * Z) * b = 15 * d₀ * Lq * ((1 + (T : ℝ)) * U) * (μ * b) := by
        rw [hZ]; ring
      have e2 : 15 * d₀ * Lq * ((1 + (T : ℝ)) * U) * (C₀ * M)
          = (15 * d₀ * Lq * C₀) * ((1 + (T : ℝ)) * U) * M := by ring
      rw [s3] at e2
      linarith only [s2, e1, e2, s4]
    exact le_of_mul_le_mul_right s5 hbpos
  have hbud : (d₀ : ℝ) * U * (3 * μ) * Real.log 2
      + ((1 + (T : ℝ)) * (d₀ * U * (3 * μ)) + ((lo s : ℕ) : ℝ) * (d₀ * (3 * μ))
          + (bandMass C (lo s) (hi s) : ℝ)) * Real.log ((max 4 q : ℕ) : ℝ)
      + hubB C ⟨d₀, T, lo s, 2 ^ n, 2 * ℓ + 2, Q, F⟩ (hi s) * Real.log 2
      + (1 - η) * M * Real.log 2 + Real.log (q + 2)
      + U * (3 * μ) * Real.log 2 ≤ D := by
    rw [hLqe]
    have e2 : (1 + (T : ℝ)) * (d₀ * U * (3 * μ)) * Lq = d₀ * Lq * Z := by rw [hZ]; ring
    have eD : D = (1 - η) * M * Real.log 2 + 3 * e₀ * M / 4 := by rw [hDdef, he₀]; ring
    have hpos : 0 ≤ e₀ * M := by positivity
    have expand : ((1 + (T : ℝ)) * (d₀ * U * (3 * μ)) + ((lo s : ℕ) : ℝ) * (d₀ * (3 * μ))
          + (bandMass C (lo s) (hi s) : ℝ)) * Lq =
        (1 + (T : ℝ)) * (d₀ * U * (3 * μ)) * Lq + ((lo s : ℕ) : ℝ) * (d₀ * (3 * μ)) * Lq
          + (bandMass C (lo s) (hi s) : ℝ) * Lq := by ring
    rw [expand]
    linarith only [bb1, e2, bb3, bb4, bb5, bb6, bb7, bb8, eD, hpos]
  have key := core4F u v w C hWF q hGq ⟨d₀, T, lo s, 2 ^ n, 2 * ℓ + 2, Q, F⟩ r (b / 8) (b / 4)
    (hi s) t nd huv hu0v hhipos (show 0 < d₀ by omega) (show 1 ≤ 2 * ℓ + 2 by omega) hNp2 huNp hF0.le
    (by rw [hF]; linarith) hFok hsf hδ0 hδ1 hγ0.le (by norm_num : (0 : ℝ) < 1 / 2) hlam0 hm0
    hm1 hD0 hBpos hdef hΓ hD hθ hL hbud
  refine term_le_min _ _ _ _ (key.trans ?_)
  rw [show -c * (B : ℝ) = -(c * B) by ring]
  -- the final constant
  have hc₀b : c₀ * b ≤ (B : ℝ) := by
    have : c₀ * (b : ℝ) ≤ c₀ * (b : ℝ) ^ 2 := by
      have h1 : (b : ℝ) ≤ (b : ℝ) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      exact mul_le_mul_of_nonneg_left h1 hc₀.le
    linarith only [this, hBb2]
  have hN3 : 3 ≤ c * B := by
    have := mul_le_mul_of_nonneg_left hc₀b hc0.le
    linarith only [this, C9]
  have hcB : 2 * (c * B) = γ ^ 2 * c₁ * Y / 64 := by rw [hc, hY]; field_simp; ring
  have hgc : γ ^ 2 * c₁ ≤ 1 := by
    have : γ ^ 2 ≤ 1 := pow_le_one₀ hγ0.le hγ1
    calc γ ^ 2 * c₁ ≤ 1 * 1 := mul_le_mul this hc11.le hc10.le zero_le_one
      _ = 1 := by norm_num
  have hgcY : γ ^ 2 * c₁ * Y ≤ Y := mul_le_of_le_one_left hY0.le hgc
  have hgcδ : γ ^ 2 * c₁ * Y ≤ δ * Y := by
    have : γ ^ 2 * c₁ ≤ δ := by
      have := mul_le_mul_of_nonneg_left hc11.le (sq_nonneg γ)
      linarith only [this, hγδ]
    exact mul_le_mul_of_nonneg_right this hY0.le
  have hgcγ : γ ^ 2 * c₁ * Y ≤ γ ^ 2 * Y := by
    have := mul_le_mul_of_nonneg_left hc11.le (sq_nonneg γ)
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) hY0.le
  have hgcc : γ ^ 2 * c₁ * Y ≤ c₁ * Y := by
    have := mul_le_mul_of_nonneg_right (pow_le_one₀ (n := 2) hγ0.le hγ1) hc10.le
    exact mul_le_mul_of_nonneg_right (by linarith only [this]) hY0.le
  have hδY := mul_le_mul_of_nonneg_left hYμ hδ0.le
  have hγY := mul_le_mul_of_nonneg_left hYμ (sq_nonneg γ)
  have hcY := mul_le_mul_of_nonneg_left hYμ hc10.le
  -- the first exceptional term
  have ht1' : Real.exp (∑ e, price7 C d₀ e) * ((3 + Real.exp (-1)) / 4) ^ t
      ≤ Real.exp (-(c * B + 3)) := by
    rw [sum_price7, hρ t, ← Real.exp_add]
    apply Real.exp_le_exp.2
    have a1 : (C.outWires 0 : ℝ) / d₀ ≤ cρ * δ * c₀ * M / 1024 := by
      rw [div_le_iff₀ hd₀pos]
      have := mul_le_mul_of_nonneg_right hd₀R hMpos.le
      linarith only [this, hW0]
    have a2 := mul_le_mul_of_nonneg_left ht2 hcρ0.le
    have a3 : δ * c₀ * M / 512 ≤ δ * B * V / 64 := by
      have h1 := mul_le_mul_of_nonneg_left hBb hδ0.le
      have h2 := mul_le_mul_of_nonneg_left hVb (by positivity : (0 : ℝ) ≤ δ * B)
      linarith only [h1, h2]
    have a3' := mul_le_mul_of_nonneg_left a3 hcρ0.le
    have a4 : 2048 * (c * B) ≤ cρ * δ * c₀ * M := by
      have h1 := mul_le_mul_of_nonneg_left hBb' hc0.le
      have h2 := mul_le_mul_of_nonneg_right C7 hMpos.le
      have h3 : 2048 * (c * B) * b ≤ cρ * δ * c₀ * M * b := by linarith only [h1, h2]
      exact le_of_mul_le_mul_right h3 hbpos
    have a5 : 8192 ≤ cρ * δ * c₀ * M := by
      have := mul_le_mul_of_nonneg_left hMb hk.le
      linarith only [this, C8]
    linarith only [a1, a2, a3', a4, a5, hcρ1]
  have ht2' := d5n_term2 B b (b / 4) nd δ (c * B) (Nat.cast_div_le) hnd2 C6 (by
    have hc1 : c ≤ 1 := by
      rw [hc, div_le_one (by positivity)]; linarith only [hgc, hR1]
    have := mul_le_mul_of_nonneg_right hc1 hBR.le
    linarith only [this, hBgeb, hbR])
  exact d4f_final _ _ μ δ γ _ (c * B) ht1' ht2'
    (by linarith only [hcB, hgcY, hYμ, hN3]) hμ0.le
    (by linarith only [hcB, hgcδ, hδY, hN3])
    (by linarith only [hcB, hgcγ, hγY, hN3])
    (by linarith only [hE7, hcB, hgcc, hcY, hN3])

end

end SelectiveLookup
