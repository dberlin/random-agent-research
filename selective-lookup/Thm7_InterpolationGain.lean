module

public import Thm7_Short

/-! # Uniform interpolation when the logarithmic gain is large -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7.Interpolation

open Finset Filter
open scoped Classical BigOperators

noncomputable section

universe uG

variable {b B r n : ℕ}

/-- Natural logarithms; changing the logarithm base modifies only constants. -/
def gain (b B : ℕ) (L : ℝ) := 1 + Real.log (1 + 2^b / (L + B))

/-- At each price pick a local exponent a' satisfying a' log b = a · gain / 4.
The large-gain threshold is constant, independent of b, B, and the circuit. -/
theorem gain_scale {a c₀ C₀ H : ℝ} (ha : 0 < a) (ha1 : 8*a ≤ 1) :
    ∃ T > (0 : ℝ), ∀ b B : ℕ, 8 ≤ b → 1 ≤ c₀ * b → c₀ * 2^b / b ≤ B → 0 < (B : ℝ) →
      ∀ L : ℝ, 0 ≤ L → T ≤ gain b B L →
      ∃ a' : ℝ, 0 < a' ∧ a' ≤ a ∧ a' * Real.log b = a * gain b B L / 4 ∧
        2 ≤ a' * Real.log b ∧ 16 * (H * Real.log 2 + 6) ≤ a' * Real.log b ∧
        64 * C₀ * 2 / c₀ ≤ (b : ℝ)^(4*a') ∧ L ≤ 2 * 2^b / (b : ℝ)^(8*a') := by
  let D := max 2 (max (16 * (H * Real.log 2 + 6)) (64 * C₀ * 2 / c₀))
  have hD : 2 ≤ D := le_max_left _ _
  refine ⟨max 2 (4 * D / a), by exact lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro b B hb hcb hBlo hB L hL hT
  let t := gain b B L
  have ht : 2 ≤ t := (le_max_left _ _).trans hT
  have ht0 : 0 < t := by linarith only [ht]
  have hDt : D ≤ a * t / 4 := by
    have := (div_le_iff₀ ha).mp ((le_max_right _ _).trans hT)
    unfold t; linarith only [this]
  have hb8 : (8 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : 0 < (b : ℝ) := by linarith only [hb8]
  have hl : 1 ≤ Real.log b := (Real.le_log_iff_exp_le hb0).mpr (by linarith [Real.exp_one_lt_d9])
  have hl0 : 0 < Real.log b := by linarith only [hl]
  have hsum : 0 < L + B := by positivity
  have hrat : (2 : ℝ)^b / (L+B) ≤ (b : ℝ)^2 := by
    rw [div_le_iff₀ hsum]
    have h := (div_le_iff₀ hb0).mp hBlo
    linarith only [mul_le_mul_of_nonneg_right hcb (by positivity : (0 : ℝ) ≤ 2^b),
      mul_le_mul_of_nonneg_right h hb0.le, mul_nonneg (sq_nonneg (b : ℝ)) hL]
  have ht4 : t ≤ 4 * Real.log b := by
    have h1 : 1 + (2 : ℝ)^b / (L+B) ≤ (b : ℝ)^3 := by
      have h2 := mul_le_mul_of_nonneg_right hb8 (sq_nonneg (b : ℝ))
      have h3 : (1 : ℝ) ≤ (b : ℝ)^2 := one_le_pow₀ (by linarith)
      linarith only [hrat,h2,h3]
    have h := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h; push_cast at h
    unfold t gain; linarith only [h,hl]
  let a' := (a * t / 4) / Real.log b
  have ha' : 0 < a' := by unfold a'; positivity
  have he : a' * Real.log b = a * t / 4 := div_mul_cancel₀ _ hl0.ne'
  have ha'a : a' ≤ a := (div_le_iff₀ hl0).mpr (by linarith only [mul_le_mul_of_nonneg_left ht4 ha.le])
  refine ⟨a',ha',ha'a,he,hD.trans (hDt.trans he.ge),
    ((le_max_left _ _).trans (le_max_right _ _)).trans (hDt.trans he.ge),?_,?_⟩
  · have hx : 64 * C₀ * 2 / c₀ ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    rw [Real.rpow_def_of_pos hb0]
    linarith only [hx,hDt,he,Real.add_one_le_exp (Real.log b * (4*a')), hD]
  · have hpow : (b : ℝ)^(8*a') ≤ 1 + 2^b / (L+B) := by
      rw [Real.rpow_def_of_pos hb0, ← Real.le_log_iff_exp_le (by positivity)]
      have hg : t = 1 + Real.log (1 + 2^b / (L+B)) := rfl
      linarith only [hg,ht,he,mul_le_mul_of_nonneg_right ha1 ht0.le]
    have hratio : 2 ≤ 1 + (2 : ℝ)^b / (L+B) := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + (2 : ℝ)^b / (L+B))
      unfold t gain at ht; linarith only [ht,h]
    have hL2 : L ≤ 2^b := by
      have h := (le_div_iff₀ hsum).mp (show 1 ≤ (2 : ℝ)^b / (L+B) by linarith only [hratio])
      linarith only [h,hB]
    have hmul : L * (2^b / (L+B)) ≤ 2^b := by
      rw [← mul_div_assoc, div_le_iff₀ hsum]
      linarith only [mul_nonneg hB.le (by positivity : (0 : ℝ) ≤ 2^b)]
    rw [le_div_iff₀ (by positivity)]
    linarith only [hL2,hmul,mul_le_mul_of_nonneg_left hpow hL]

set_option maxHeartbeats 2000000 in
theorem high_gain (d n : ℕ) (Cw c₀ C₀ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (q : ℕ) :
    ∃ c > (0 : ℝ), ∃ T > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : Addr b B → G) (v : (Word b → Bool) → G)
        (C : Circuit b B d) (w : G), C.WF → C.GroupOrderLe q → Short C n →
        (C.wires : ℝ) ≤ Cw * 2^b → ∀ L : ℝ, 0 ≤ L → C.outputCost ≤ L → T ≤ gain b B L →
        term u v C w ≤ min (prob u v w) (Real.exp (-c * B * gain b B L)) := by
  obtain ⟨cρ, hcρ, hcρ1, hρ⟩ := d5n_rho
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = |Cw| / c₀ := ⟨_,rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  obtain ⟨d₀, hd₀⟩ := exists_nat_gt (256 * W / cρ)
  have hdR : (0 : ℝ) < d₀ := lt_of_le_of_lt (by positivity) hd₀
  have hd : 0 < d₀ := by exact_mod_cast hdR
  have hdW := (div_lt_iff₀ hcρ).mp hd₀
  obtain ⟨H,hH⟩ : ∃ x : ℝ, x = 3 * (d₀ * ((n : ℝ)+1) + 2*W) := ⟨_,rfl⟩
  have hH0 : 0 ≤ H := by rw [hH]; positivity
  obtain ⟨K,hK⟩ : ∃ x : ℝ, x = shortK d₀ n q H := ⟨_,rfl⟩
  have hK1 : 1 ≤ K := hK ▸ shortK_ge d₀ n q hH0
  obtain ⟨a₀, ha₀, ha1, hsel⟩ := short_scales d₀ n hd (64*C₀*K) 1 (by positivity) one_pos
  obtain ⟨T,hT0,hgain⟩ := gain_scale (H := H) (c₀ := c₀) (C₀ := C₀) ha₀ ha1
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp (hsel.and (short_limits (C₀ := C₀) ha₀ hc₀ hcρ H 2))
  refine ⟨a₀/64, by positivity, T,hT0,b₀, ?_⟩
  intro b hb B hBlo hBhi G _ u v C w hWF hG hs hwire L hL0 hL hTg
  obtain ⟨⟨p, hpd, hok, hsq, hT, hscale₀⟩, hb8, hcb, hb32, _, _, _, hsmall₀⟩ := hb₀ b hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : 0 < (b : ℝ) := by linarith only [hb1]
  have hBR : (32 : ℝ) ≤ B := hb32.trans hBlo
  have hB1 : (1 : ℝ) ≤ B := by linarith only [hBR]
  have hB0 : 0 < (B : ℝ) := by linarith only [hB1]
  have hB : 0 < B := by exact_mod_cast hB0
  obtain ⟨a,ha,haa,he,hlog,hbig,hx,hlow⟩ := hgain b B hb8 hcb hBlo hB0 L hL0 hTg
  have hscale : 64*C₀*K*(1+(p.T : ℝ))*p.u₀*((b : ℝ)^a)^4 ≤ b := by
    refine le_trans ?_ hscale₀
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (Real.rpow_le_rpow_of_exponent_le hb1 haa) 4) (by positivity)
  have hsmall : a / 16 * Real.log b + 5 ≤ cρ * b / 1024 := by
    linarith only [hsmall₀,mul_le_mul_of_nonneg_right haa (Real.log_nonneg hb1)]
  have hBb := (div_le_iff₀ hb0).mp hBlo
  have hw : (C.wires : ℝ) ≤ W * B * b := by
    have hWc : Cw ≤ W * c₀ := by rw [hW, div_mul_cancel₀ _ hc₀.ne']; exact le_abs_self _
    linarith only [hwire, mul_le_mul_of_nonneg_right hWc (by positivity : (0 : ℝ) ≤ 2^b),
      mul_le_mul_of_nonneg_left hBb hW0]
  have hT' : (b : ℝ) ≤ p.T * ((p.Q+1 : ℕ) : ℝ) := by exact_mod_cast hT
  have hheavy : ((heavy C p.T).card : ℝ) / ((p.Q+1 : ℕ) : ℝ) ≤ W * B := by
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hb0
    have hh : ((heavy C p.T).card : ℝ) * p.T ≤ C.wires := by exact_mod_cast card_heavy C hs p.T
    linarith only [mul_le_mul_of_nonneg_left hT' (Nat.cast_nonneg (α := ℝ) (heavy C p.T).card),
      mul_le_mul_of_nonneg_right (hh.trans hw) (Nat.cast_nonneg (α := ℝ) (p.Q+1))]
  have hhub : 3 * (p.d₀ * ((n : ℝ)+1) * B + 2 * ((heavy C p.T).card / (p.Q+1 : ℕ))) ≤ H * B := by
    rw [hpd,hH]; linarith only [hheavy]
  obtain ⟨θ,ht,hθ,hcost⟩ := short_theta hC₀ hc₀ hK1 hb1 (le_refl (8*a)) hok.hu
    hBlo hBhi hscale hx
  have hL' := hL.trans hlow
  have hbud := short_budget (p := p) (n := n) (q := q) (K := K) hH0 (by rw [hpd]; exact hK) hok.hu hB
    (L := C.outputCost) (D := θ * B / 8) (by linarith only [hL',hcost])
  let R := (b : ℝ)^a
  have hR : 0 < R := by unfold R; positivity
  have hR1 : 1 ≤ R := Real.one_le_rpow hb1 ha.le
  have hln : Real.log R = a * Real.log b := Real.log_rpow hb0 _
  have hcap : ((2 : ℝ)^p.u₀)⁻¹ ≤ R * (B / (2 : ℝ)^b) := by
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hR1)
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hcb (by positivity : (0 : ℝ) ≤ 2^b),
      mul_le_mul_of_nonneg_right hBb hb0.le, mul_le_mul_of_nonneg_left hsq hB0.le]
  let t := ⌊(B : ℝ) * b / 64⌋₊
  let nd := ⌊(B : ℝ) / 8⌋₊
  have ht1 : (t : ℝ) ≤ (B : ℝ)*b/64 := Nat.floor_le (by positivity)
  have ht2 : (B : ℝ)*b/64 < (t : ℝ)+1 := Nat.lt_floor_add_one _
  have hnd1 : (nd : ℝ) ≤ (B : ℝ)/8 := Nat.floor_le (by positivity)
  have hnd2 : (B : ℝ)/8 < (nd : ℝ)+1 := Nat.lt_floor_add_one _
  have hdef : (nd : ℝ) + t / ((b/4+1-b/8 : ℕ) : ℝ) ≤ (B : ℝ)/2 := by
    have h1 : (b : ℝ) ≤ 8 * ((b/4+1-b/8 : ℕ) : ℝ) := by exact_mod_cast (show b ≤ 8*(b/4+1-b/8) by omega)
    have h2 : (t : ℝ) / ((b/4+1-b/8 : ℕ) : ℝ) ≤ (B : ℝ)/8 := by
      rw [div_le_iff₀ (by linarith only [h1,hb0])]
      linarith only [ht1,mul_le_mul_of_nonneg_left h1 hB0.le]
    linarith only [hnd1,h2,hB0]
  have hcore := short_core u v w C hWF q hG hs p (b/8) (b/4) t nd hok (by omega) hdef hB hR
    (by rw [hln]; exact hlog) ht (by positivity : 0 ≤ θ * B / 8) (by linarith only) hθ hcap hR1 hhub hbud
  let N := a / 16 * B * Real.log b
  have hN : N + 3 + B + 1 ≤ cρ * B * b / 1024 := by
    unfold N; linarith only [mul_le_mul_of_nonneg_right hsmall hB0.le, hB1]
  rw [neg_mul, neg_mul, show a₀/64 * (B : ℝ) * gain b B L = N by
    unfold N; linarith only [congrArg (fun x : ℝ => (B : ℝ) * x) he]]
  refine term_le_min u v C w (hcore.trans (short_final (N := N) ?_ ?_ ?_))
  · rw [hρ, ← Real.exp_add, Real.exp_le_exp, hpd]
    have hw0 : (C.outWires 0 : ℝ) ≤ W * B * b := (Nat.cast_le.mpr (out0_le C hs)).trans hw
    have hdiv : (C.outWires 0 : ℝ)/d₀ ≤ cρ * B * b / 256 := by
      rw [div_le_iff₀ hdR]
      linarith only [hw0, mul_le_mul_of_nonneg_right hdW.le (by positivity : 0 ≤ (B : ℝ) * b)]
    linarith only [hdiv,hN,hB0,hcρ1,mul_le_mul_of_nonneg_left ht2.le hcρ.le,
      show 0 ≤ cρ * B * b by positivity]
  · apply short_tail B b (b/4) nd N
    · have h : 4 * ((b/4 : ℕ) : ℝ) ≤ b := by exact_mod_cast (show 4*(b/4) ≤ b by omega)
      linarith only [h]
    · linarith only [hnd2,hBR]
    · linarith only [hN, mul_le_mul_of_nonneg_right hcρ1 (by positivity : 0 ≤ (B : ℝ) * b),
        show 0 ≤ (B : ℝ) * b by positivity]
  · rw [hln]; unfold N
    linarith only [mul_le_mul_of_nonneg_right hbig hB0.le,
      mul_le_mul_of_nonneg_right hlog hB0.le, hB1,
      show 0 ≤ H * B * Real.log 2 by have := Real.log_pos one_lt_two; positivity]


end

end SelectiveLookup.Thm7.Interpolation
