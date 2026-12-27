module

public import Thm7_ShortNum
public import Thm7_ShortCore
public import Thm7_Prob

/-! # Theorem 7 (i) and (ii): logarithmic saving per row -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Filter Finset
open scoped Classical BigOperators

noncomputable section

universe uG

namespace Thm7

theorem short_limits {a c₀ C₀ cρ : ℝ} (ha : 0 < a) (hc₀ : 0 < c₀)
    (hcρ : 0 < cρ) (H X : ℝ) :
    ∀ᶠ b : ℕ in atTop, 8 ≤ b ∧ (1 : ℝ) ≤ c₀ * b ∧
      (32 : ℝ) ≤ c₀ * 2^b / b ∧ 64 * C₀ * X / c₀ ≤ (b : ℝ)^(4*a) ∧
      2 ≤ a * Real.log b ∧ 16 * (H * Real.log 2 + 6) ≤ a * Real.log b ∧
      a / 16 * Real.log b + 5 ≤ cρ * b / 1024 := by
  have hlog := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [eventually_ge_atTop 8,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1/c₀),
    d4n_eventually_pow_le 1 one_pos (32/c₀) 1,
    ((tendsto_rpow_atTop (by positivity : 0 < 4*a)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (64*C₀*X/c₀),
    hlog.eventually_ge_atTop (2/a), hlog.eventually_ge_atTop (16*(H * Real.log 2+6)/a),
    d4n_eventually_logb_le (128 * a * Real.log 2 / cρ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (10240/cρ)]
    with b hb h1 h2 h3 h4 h5 h6 h7
  have hb0 : 0 < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have h1' := (div_le_iff₀ hc₀).mp (show 1/c₀ ≤ b from h1)
  rw [pow_one, Real.rpow_one, div_mul_eq_mul_div, div_le_iff₀ hc₀] at h2
  have h4' := (div_le_iff₀ ha).mp (show 2/a ≤ Real.log b from h4)
  have h5' := (div_le_iff₀ ha).mp (show 16*(H * Real.log 2+6)/a ≤ Real.log b from h5)
  have h7' := (div_le_iff₀ hcρ).mp (show 10240/cρ ≤ b from h7)
  have he : Real.log 2 * Real.logb 2 b = Real.log b := by
    rw [Real.logb, mul_div_cancel₀ _ (Real.log_pos one_lt_two).ne']
  rw [div_mul_eq_mul_div, div_le_iff₀ hcρ, mul_assoc (128 * a), he] at h6
  exact ⟨hb, by linarith, (le_div_iff₀ hb0).mpr (by linarith), h3, by linarith, by linarith,
    by linarith only [h6,h7']⟩

set_option maxHeartbeats 2000000 in
theorem short_bound (d n : ℕ) (Cw ε CL c₀ C₀ : ℝ) (hε : 0 < ε) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (q : ℕ) :
    ∃ c > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ (G : Type uG) [AddCommGroup G] (u : Addr b B → G) (v : (Word b → Bool) → G)
        (C : Circuit b B d) (w : G), C.WF → C.GroupOrderLe q → Short C n →
        (C.wires : ℝ) ≤ Cw * 2^b → C.outputCost ≤ CL * 2^b / (b : ℝ)^ε →
        term u v C w ≤ min (prob u v w) (Real.exp (-c * B * Real.log b)) := by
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
  obtain ⟨a, ha, haε, hsel⟩ := short_scales d₀ n hd (64*C₀*K) ε (by positivity) hε
  obtain ⟨b₀,hb₀⟩ := eventually_atTop.mp (hsel.and (short_limits (C₀ := C₀) ha hc₀ hcρ H |CL|))
  refine ⟨a/16, by positivity, b₀, ?_⟩
  intro b hb B hBlo hBhi G _ u v C w hWF hG hs hwire hL
  obtain ⟨⟨p, hpd, hok, hsq, hT, hscale⟩, hb8, hcb, hb32, hx, hlog, hbig, hsmall⟩ := hb₀ b hb
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hb0 : 0 < (b : ℝ) := by linarith only [hb1]
  have hBR : (32 : ℝ) ≤ B := hb32.trans hBlo
  have hB1 : (1 : ℝ) ≤ B := by linarith only [hBR]
  have hB0 : 0 < (B : ℝ) := by linarith only [hB1]
  have hB : 0 < B := by exact_mod_cast hB0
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
  obtain ⟨θ,ht,hθ,hcost⟩ := short_theta hC₀ hc₀ hK1 hb1 haε hok.hu
    hBlo hBhi hscale hx
  have hL' : C.outputCost ≤ |CL| * 2^b / (b : ℝ)^ε := hL.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (by positivity))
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
  rw [neg_mul, neg_mul]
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

end Thm7

open Thm7

/-- Theorem 7 (i). -/
theorem theorem7Depth4 : Theorem7Depth4.{uG} := by
  intro Cw ε CL c₀ C₀ hε hc₀ hC₀ q _
  obtain ⟨c,hc,b₀,h⟩ := short_bound.{uG} 4 0 Cw ε CL c₀ C₀ hε hc₀ hC₀ q
  exact ⟨c,hc,b₀,fun b hb B h1 h2 G _ u v Cf w hf hg =>
    h b hb B h1 h2 G u v (Cf w) w hf hg (Or.inl rfl)⟩

/-- Theorem 7 (ii). -/
theorem theorem7Depth5Reach : Theorem7Depth5Reach.{uG} := by
  intro Cw ε CL c₀ C₀ hε hc₀ hC₀ q _ n
  obtain ⟨c,hc,b₀,h⟩ := short_bound.{uG} 5 n Cw ε CL c₀ C₀ hε hc₀ hC₀ q
  exact ⟨c,hc,b₀,fun b hb B h1 h2 G _ u v Cf w hf hg hn =>
    h b hb B h1 h2 G u v (Cf w) w hf hg (Or.inr ⟨rfl,hn⟩)⟩

end

end SelectiveLookup
