module

public import Theorem2Statement
public import Thm2_Core
public import Thm2_Numerics
public import Thm2_Live

/-!
# Theorem 2: `W₁ = Ω(M)` at either depth

Every bottom wire is priced at one. At the end of the greedy exposure no gate
is live, so the circuit is constant on every cube up to the output rule. The
argument works at every depth.
-/

@[expose] public section

namespace SelectiveLookup

open Finset Filter
open scoped Classical

noncomputable section

variable {b B d : ℕ}

namespace Thm2

/-- Unit prices on the bottom wires. -/
def priceOne (C : Circuit b B d) (e : PinIx C) : ℝ := if e.src ≠ none then 1 else 0

theorem priceOne_nonneg (C : Circuit b B d) (e : PinIx C) : 0 ≤ priceOne C e := by
  unfold priceOne
  split_ifs <;> norm_num

theorem sum_priceOne (C : Circuit b B d) : ∑ e, priceOne C e = (C.outWires 0 : ℝ) := by
  unfold priceOne
  rw [Finset.sum_boole, Wires4.card_src]

theorem live_empty_one (C : Circuit b B d) (π : PA b B) (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (priceOne C) π i j < 1) :
    liveGates C π R = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨e, he, hsrc⟩ := exists_wire_of_live C π R hs
  have h := price_lt_one C (priceOne C) (priceOne_nonneg C) π R hload he
  unfold priceOne at h
  rw [hsrc] at h
  simp at h

/-- The scale `r = ⌊(1 - α) b⌋`: bounds on `μ = B / 2 ^ r`. -/
theorem mu_bounds {b B : ℕ} {α c₀ C₀ : ℝ} (hb : 1 ≤ b) (hα1 : α ≤ 1)
    (hB1 : c₀ * 2 ^ b / b ≤ B) (hB2 : (B : ℝ) ≤ C₀ * 2 ^ b / b) :
    c₀ * ((2 : ℝ) ^ b) ^ α / b ≤ (B : ℝ) / 2 ^ ⌊(1 - α) * b⌋₊ ∧
      (B : ℝ) / 2 ^ ⌊(1 - α) * b⌋₊ ≤ 2 * C₀ * ((2 : ℝ) ^ b) ^ α / b := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hT1 : (2 : ℝ) ^ ⌊(1 - α) * b⌋₊ ≤ ((2 : ℝ) ^ b) ^ (1 - α) :=
    thm2_two_pow_floor_le _ (by linarith) b
  have hT2 : ((2 : ℝ) ^ b) ^ (1 - α) ≤ 2 * 2 ^ ⌊(1 - α) * b⌋₊ := thm2_le_two_pow_floor _ b
  have hsplit : ((2 : ℝ) ^ b) ^ α * ((2 : ℝ) ^ b) ^ (1 - α) = 2 ^ b := by
    rw [thm2_rpow_split _ hM α 1, Real.rpow_one]
  have hA : (0 : ℝ) < ((2 : ℝ) ^ b) ^ α := by positivity
  have hY : (0 : ℝ) < ((2 : ℝ) ^ b) ^ (1 - α) := by positivity
  have hT : (0 : ℝ) < 2 ^ ⌊(1 - α) * b⌋₊ := by positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  constructor
  · have e1 : c₀ * ((2 : ℝ) ^ b) ^ α / b =
        (c₀ * (((2 : ℝ) ^ b) ^ α * ((2 : ℝ) ^ b) ^ (1 - α)) / b) / ((2 : ℝ) ^ b) ^ (1 - α) := by
      field_simp
    rw [e1, hsplit]
    exact (div_le_div_of_nonneg_right hB1 hY.le).trans (div_le_div_of_nonneg_left hB0 hT hT1)
  · have hC0 : 0 ≤ C₀ * 2 ^ b / b := hB0.trans hB2
    have e2 : 2 * C₀ * ((2 : ℝ) ^ b) ^ α / b =
        (C₀ * (((2 : ℝ) ^ b) ^ α * ((2 : ℝ) ^ b) ^ (1 - α)) / b) /
          (((2 : ℝ) ^ b) ^ (1 - α) / 2) := by
      field_simp
    rw [e2, hsplit]
    exact (div_le_div_of_nonneg_right hB2 hT.le).trans
      (div_le_div_of_nonneg_left hC0 (by positivity) (by linarith))

end Thm2

open Thm2 in
/-- **Theorem 2, the linear bound**, with `τ = 1 / 16`. -/
theorem theorem2_linear_at : Theorem2LinearAt (1 / 16) := by
  intro a c₀ C₀ ha ha1 hc₀ hC₀ q _
  have hη0 : 0 < (1 - a) / 4 := by linarith
  have hαη : a + (1 - a) / 4 < (1 + a) / 2 := by linarith
  have hα1 : (1 + a) / 2 < 1 := by linarith
  have hα0 : 0 < (1 + a) / 2 := by linarith
  have hev := (thm2_eventually a ((1 + a) / 2) ((1 - a) / 4) c₀ ha ha1 hη0 hαη hc₀).and
    ((d4n_eventually_pow_le (1 - (1 + a) / 2) (by linarith)
      (16 * (Real.log (q + 2) + 6 * C₀)) 0).and (eventually_ge_atTop ⌈2048 * C₀⌉₊))
  obtain ⟨b₀, hb₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨(1 - a) / 4 * c₀ / 2048, by positivity, b₀, ?_⟩
  intro b hb B hB1 hB2 d _ C hC hCq hL hcorr
  obtain ⟨⟨hb1, hN6, hf3, hf4, hf5⟩, hf6, hf7⟩ := hb₀ b hb
  by_contra hW
  rw [not_le] at hW
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hb0 : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hM1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have hA1 : (1 : ℝ) ≤ ((2 : ℝ) ^ b) ^ ((1 + a) / 2) := Real.one_le_rpow hM1 hα0.le
  have hY1 : (1 : ℝ) ≤ ((2 : ℝ) ^ b) ^ (1 - (1 + a) / 2) :=
    Real.one_le_rpow hM1 (by linarith)
  have hsplit : ((2 : ℝ) ^ b) ^ ((1 + a) / 2) * ((2 : ℝ) ^ b) ^ (1 - (1 + a) / 2) = 2 ^ b := by
    rw [thm2_rpow_split _ hM ((1 + a) / 2) 1, Real.rpow_one]
  have hAM : ((2 : ℝ) ^ b) ^ ((1 + a) / 2) ≤ 2 ^ b := by
    calc ((2 : ℝ) ^ b) ^ ((1 + a) / 2) = ((2 : ℝ) ^ b) ^ ((1 + a) / 2) * 1 := (mul_one _).symm
      _ ≤ ((2 : ℝ) ^ b) ^ ((1 + a) / 2) * ((2 : ℝ) ^ b) ^ (1 - (1 + a) / 2) :=
          mul_le_mul_of_nonneg_left hY1 (by positivity)
      _ = 2 ^ b := hsplit
  have hBpos : 0 < B := by
    have : (0 : ℝ) < B := lt_of_lt_of_le (by positivity) hB1
    exact_mod_cast this
  have hBR : (0 : ℝ) < B := by exact_mod_cast hBpos
  obtain ⟨hμlo, hμhi⟩ := mu_bounds (α := (1 + a) / 2) hb1 hα1.le hB1 hB2
  have hμ0 : (0 : ℝ) < (B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊ := by positivity
  have hb2048 : 2048 * C₀ ≤ b := (Nat.le_ceil _).trans (by exact_mod_cast hf7)
  have hμb : (B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊ * b ≤
      2 * C₀ * ((2 : ℝ) ^ b) ^ ((1 + a) / 2) := by
    rw [le_div_iff₀ hb0] at hμhi
    exact hμhi
  have hμM : (B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊ ≤ 2 ^ b / 1024 := by
    have h1 : 2 * C₀ * ((2 : ℝ) ^ b) ^ ((1 + a) / 2) ≤
        ((2 : ℝ) ^ b) ^ ((1 + a) / 2) / 1024 * b := by
      nlinarith [mul_le_mul_of_nonneg_left hb2048 (le_trans zero_le_one hA1)]
    have h2 : (B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊ * b ≤ 2 ^ b / 1024 * b :=
      hμb.trans (h1.trans (by nlinarith))
    exact le_of_mul_le_mul_right h2 hb0
  obtain ⟨hμN, h5⟩ := thm2_mu_facts (R0 := (2 : ℝ) ^ ⌊(1 - a) / 4 * b⌋₊)
    (E := ((2 : ℝ) ^ b) ^ ((1 - a) / 4)) hbR (by linarith) (by positivity)
    (thm2_two_pow_floor_le _ hη0.le b) hμlo hf3 hf4
  have hsteps := thm2_steps (P := (C.outWires 0 : ℝ)) hb1 hη0.le hB1
    (by linarith) (show (1 : ℝ) ≤ ((2 : ℝ) ^ b) ^ a by linarith) hf5
  have hr₀ : ⌊(1 - a) / 4 * b⌋₊ < b := (Nat.floor_lt (by positivity)).2 (by nlinarith)
  have hθ : 4 ≤ 2 * (7 / 8) * (2 : ℝ) ^ b /
      (3 * ((B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hbud : (0 : ℝ) * Real.log 2 + 0 * Real.log ((max 4 q : ℕ) : ℝ)
      + 0 * Real.log 2 + 2 ^ b / 16 + Real.log (q + 2)
      + 3 * ((B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊) * b * Real.log 2 ≤ 2 ^ b / 8 := by
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hl2' : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hlq : 0 ≤ Real.log (q + 2) := Real.log_nonneg (by linarith)
    rw [pow_zero, mul_one] at hf6
    have h1 : 3 * ((B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊) * b * Real.log 2 ≤
        6 * C₀ * ((2 : ℝ) ^ b) ^ ((1 + a) / 2) := by
      have : (B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊ * b * Real.log 2 ≤
          2 * C₀ * ((2 : ℝ) ^ b) ^ ((1 + a) / 2) * 1 :=
        mul_le_mul hμb hl2 hl2' (le_trans (by positivity) hμb)
      linarith
    have h2 : Real.log (q + 2) ≤ Real.log (q + 2) * ((2 : ℝ) ^ b) ^ ((1 + a) / 2) :=
      le_mul_of_one_le_right hlq hA1
    have h3 : 16 * (Real.log (q + 2) + 6 * C₀) * ((2 : ℝ) ^ b) ^ ((1 + a) / 2) ≤ 2 ^ b := by
      calc 16 * (Real.log (q + 2) + 6 * C₀) * ((2 : ℝ) ^ b) ^ ((1 + a) / 2)
          ≤ ((2 : ℝ) ^ b) ^ (1 - (1 + a) / 2) * ((2 : ℝ) ^ b) ^ ((1 + a) / 2) :=
            mul_le_mul_of_nonneg_right hf6 (by positivity)
        _ = 2 ^ b := by rw [mul_comm]; exact hsplit
    linarith
  have hcore := thm2_core C hC q hCq hBpos (priceOne C) (priceOne_nonneg C) (fun _ => ∅)
    ⌊(1 - (1 + a) / 2) * b⌋₊ ⌊(1 - a) / 4 * b⌋₊
    ⌊(1 / 8 : ℝ) * ((⌊(1 - a) / 4 * b⌋₊ : ℝ) + 1) * B / 32⌋₊ hr₀
    (δ := 1 / 8) (lam := 2) (m := 7 / 8) (D := 2 ^ b / 8) (Lmax := 2 ^ b / 16)
    (P := (C.outWires 0 : ℝ)) (NL := 0) (NK := 0) (H := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (Nat.floor_le (by positivity)) (thm2_hD b) hθ (by linarith) (sum_priceOne C).le
    (by simp [hubTotal])
    (fun π R hload _ => by
      rw [live_empty_one C π R hload]
      simp [knownTotal_empty])
    hbud
  have hlt := thm2_sum_lt (b := b)
    (t := ⌊(1 / 8 : ℝ) * ((⌊(1 - a) / 4 * b⌋₊ : ℝ) + 1) * B / 32⌋₊)
    (r₀ := ⌊(1 - a) / 4 * b⌋₊) (μ := (B : ℝ) / 2 ^ ⌊(1 - (1 + a) / 2) * b⌋₊)
    (N := ((2 : ℝ) ^ b) ^ a) (P := (C.outWires 0 : ℝ)) (H := 0) hN6 hμN hμM hsteps h5
    (by rw [zero_mul]; positivity)
  exact absurd (hcorr.trans hcore) (not_le.2 hlt)

/-- **Theorem 2, the linear bound.** -/
theorem theorem2_linear : Theorem2Linear := ⟨1 / 16, by norm_num, theorem2_linear_at⟩

end

end SelectiveLookup
