module

public import Thm2_Linear

/-!
# Theorem 2 at depth five

Paper, "Depth five: two successive splits", in the framework of `thm2_core`.
Put `σ = 1 + S₂ / M` and `s = log b + log σ`. Choose `2 ^ z ≈ b⁴ σ` and
`2 ^ w ≈ b²` up to constants. The scales are `i < I ≈ log (b / s)`, with bands
`[lo_i, hi_i)`, `lo_i = 2 ^ ((2^i - 1) z)`, `hi_i = lo_{i+1} = 2^z lo_i²`, and
rows sampled at rate `2 ^ -(2 t_i + w)`, `lo_i = 2 ^ t_i`. Bottom wires into
medium gates of layer 1 cost one and all others `1 / b²` (`price4`); the hubs
are the heavy gates of layers 1 and 2 (`Hub5`). If `b / s` is bounded, the
linear bound suffices.
-/

@[expose] public section

namespace SelectiveLookup

open Finset Filter
open scoped Classical

noncomputable section

namespace Thm2

variable {b B d : ℕ}

/-- Hubs cost `hi` wires each, not counting wires to the output. -/
theorem hubTotal5_mul_le (C : Circuit b B 5) (hi : ℕ) :
    hubTotal C (Hub5 C hi) * hi ≤ reach C 1 + reach C 2 := by
  have key : ∀ l, ((range (C.width l)).filter fun g => hi ≤ degTo C l g).card * hi ≤
      reach C l := by
    intro l
    calc ((range (C.width l)).filter fun g => hi ≤ degTo C l g).card * hi
        = ∑ _g ∈ (range (C.width l)).filter fun g => hi ≤ degTo C l g, hi := by simp
      _ ≤ ∑ g ∈ (range (C.width l)).filter fun g => hi ≤ degTo C l g, degTo C l g :=
          Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2
      _ ≤ reach C l := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hH1 : Hub5 C hi 1 = (range (C.width 1)).filter fun g => hi ≤ degTo C 1 g :=
    by simp [Hub5]
  have hH2 : Hub5 C hi 2 = (range (C.width 2)).filter fun g => hi ≤ degTo C 2 g :=
    by simp [Hub5]
  have hH3 : Hub5 C hi 3 = ∅ := by simp [Hub5]
  have h1 : hubTotal C (Hub5 C hi) ≤
      ((range (C.width 1)).filter fun g => hi ≤ degTo C 1 g).card +
        ((range (C.width 2)).filter fun g => hi ≤ degTo C 2 g).card := by
    unfold hubTotal
    have h123 : Finset.Ico 1 (5 - 1) = {1, 2, 3} := by decide
    rw [h123, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
    show ((Hub5 C hi 1).filter (· < C.width 1)).card +
      (((Hub5 C hi 2).filter (· < C.width 2)).card +
        ((Hub5 C hi 3).filter (· < C.width 3)).card) ≤ _
    rw [hH1, hH2, hH3, Finset.filter_empty, Finset.card_empty, Nat.add_zero]
    exact Nat.add_le_add (Finset.card_le_card (Finset.filter_subset _ _))
      (Finset.card_le_card (Finset.filter_subset _ _))
  calc hubTotal C (Hub5 C hi) * hi
      ≤ (((range (C.width 1)).filter fun g => hi ≤ degTo C 1 g).card +
          ((range (C.width 2)).filter fun g => hi ≤ degTo C 2 g).card) * hi :=
        Nat.mul_le_mul_right _ h1
    _ = ((range (C.width 1)).filter fun g => hi ≤ degTo C 1 g).card * hi +
          ((range (C.width 2)).filter fun g => hi ≤ degTo C 2 g).card * hi := Nat.add_mul _ _ _
    _ ≤ reach C 1 + reach C 2 := Nat.add_le_add (key 1) (key 2)

/-- The wires out of medium gates of layer 2, over disjoint bands. -/
theorem sum_medOut_le_reach (C : Circuit b B d) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ T, ∀ s' ∈ T, s < s' → hi s ≤ lo s') :
    ∑ s ∈ T, medOut C (lo s) (hi s) ≤ reach C 2 := by
  obtain ⟨A, hA⟩ : ∃ A : ℕ → Finset ℕ, ∀ s, A s =
      (range (C.width 2)).filter fun g => IsMedium C 2 (lo s) (hi s) g := ⟨_, fun _ => rfl⟩
  have hlt : ∀ s ∈ T, ∀ s' ∈ T, s < s' → Disjoint (A s) (A s') := by
    intro s hs s' hs' hss
    rw [Finset.disjoint_left]
    intro g hg hg'
    rw [hA] at hg hg'
    have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    have h3 := h s hs s' hs' hss
    unfold IsMedium at h1 h2
    omega
  have hdis : (T : Set ℕ).PairwiseDisjoint A := by
    intro s hs s' hs' hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hlt s (Finset.mem_coe.1 hs) s' (Finset.mem_coe.1 hs') h'
    · exact (hlt s' (Finset.mem_coe.1 hs') s (Finset.mem_coe.1 hs) h').symm
  calc ∑ s ∈ T, medOut C (lo s) (hi s) = ∑ s ∈ T, ∑ g ∈ A s, degTo C 2 g := by
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hA]
        rfl
    _ = ∑ g ∈ T.biUnion A, degTo C 2 g := (Finset.sum_biUnion hdis).symm
    _ ≤ reach C 2 := Finset.sum_le_sum_of_subset (fun g hg => by
        obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 hg
        rw [hA] at hs
        exact (Finset.mem_filter.1 hs).1)

/-- Some band has few medium wires. -/
theorem exists_med5 (C : Circuit b B d) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ T, ∀ s' ∈ T, s < s' → hi s ≤ lo s') (hT : T.Nonempty) :
    ∃ s ∈ T, (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) * T.card ≤
      C.outWires 0 + reach C 2 := by
  by_contra hcon
  have hcon : ∀ s ∈ T, C.outWires 0 + reach C 2 <
      (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) * T.card :=
    fun s hs => not_le.1 fun hle => hcon ⟨s, hs, hle⟩
  have h1 : ∑ s ∈ T, (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) ≤
      C.outWires 0 + reach C 2 := by
    rw [Finset.sum_add_distrib]
    exact Nat.add_le_add (Wires4.sum_medWires_le C T lo hi h) (sum_medOut_le_reach C T lo hi h)
  have h2 : ∑ _s ∈ T, (C.outWires 0 + reach C 2) <
      ∑ s ∈ T, (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) * T.card :=
    Finset.sum_lt_sum_of_nonempty hT hcon
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_right T.card h1
  rw [Nat.mul_comm] at h2
  omega

/-- **Depth five at one scale.** -/
theorem depth5_contra (C : Circuit b B 5) (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q)
    (hb : 1 ≤ b) (hB : 0 < B) (lo hi r : ℕ) {η c₀ N : ℝ} (hη : 0 ≤ η) (hη1 : η < 1)
    (hB1 : c₀ * 2 ^ b / b ≤ B)
    (hL : C.outputCost ≤ 1 / 16 * 2 ^ b)
    (hprice : (medWires C lo hi : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2 ≤
      η * c₀ * 2 ^ b / 2048)
    (hN : 6 ≤ N) (hNM : 8192 * N ≤ η * c₀ * 2 ^ b) (hμN : 256 * N ≤ (B : ℝ) / 2 ^ r)
    (hμM : (B : ℝ) / 2 ^ r ≤ 2 ^ b / 1024)
    (h5 : (b : ℝ) + 2 * N ≤ (B : ℝ) / 2 ^ r / (8192 * 2 ^ ⌊η * b⌋₊))
    (hH : (hubTotal C (Hub5 C hi) : ℝ) ≤ (B : ℝ) / 2 ^ r / 128)
    (hbud : (b : ℝ) ^ 2 * (3 * ((B : ℝ) / 2 ^ r) * b) * Real.log 2
      + ((1 + (lo : ℝ)) ^ 2 * ((b : ℝ) ^ 2 * (3 * ((B : ℝ) / 2 ^ r) * b)) + medOut C lo hi) *
          Real.log ((max 4 q : ℕ) : ℝ)
      + (B : ℝ) / 2 ^ r / 128 * Real.log 2 + 2 ^ b / 16 + Real.log (q + 2)
      + 3 * ((B : ℝ) / 2 ^ r) * b * Real.log 2 ≤ 2 ^ b / 8) :
    C.corr < Real.exp (-N) := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hμ0 : (0 : ℝ) < (B : ℝ) / 2 ^ r := by positivity
  have hsteps := thm2_steps (P := ∑ e, price4 C lo hi e) hb hη hB1
    ((Wires4.sum_price4_le C lo hi).trans hprice) (by linarith) hNM
  have hr₀ : ⌊η * b⌋₊ < b := (Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_left hb0 hη1)
  have hθ : 4 ≤ 2 * (7 / 8) * (2 : ℝ) ^ b / (3 * ((B : ℝ) / 2 ^ r)) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hcore := thm2_core C hC q hq hB (price4 C lo hi) (Wires4.price4_nonneg C lo hi)
    (Hub5 C hi) r ⌊η * b⌋₊ ⌊(1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32⌋₊ hr₀
    (δ := 1 / 8) (lam := 2) (m := 7 / 8) (D := 2 ^ b / 8) (Lmax := 2 ^ b / 16)
    (P := ∑ e, price4 C lo hi e)
    (NL := (b : ℝ) ^ 2 * (3 * ((B : ℝ) / 2 ^ r) * b))
    (NK := (1 + (lo : ℝ)) ^ 2 * ((b : ℝ) ^ 2 * (3 * ((B : ℝ) / 2 ^ r) * b)) + medOut C lo hi)
    (H := (B : ℝ) / 2 ^ r / 128)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (Nat.floor_le (by positivity)) (thm2_hD b) hθ (by linarith) le_rfl hH
    (fun π R hload hF => by
      constructor
      · have h1 : ((liveGates C π R).card : ℝ) ≤
            (((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card : ℕ) :
              ℝ) := Nat.cast_le.2 (Wires4.card_live_le C π R)
        exact h1.trans ((Wires4.live_wires_le C lo hi π R hb hload).trans
          (mul_le_mul_of_nonneg_left hF (by positivity)))
      · exact (Wires5.knownTotal_le C hC lo hi π R hb hload).trans
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hF (by positivity)) (by positivity)) _))
    hbud
  have hlt := thm2_sum_lt (b := b)
    (t := ⌊(1 / 8 : ℝ) * ((⌊η * b⌋₊ : ℝ) + 1) * B / 32⌋₊)
    (r₀ := ⌊η * b⌋₊) (μ := (B : ℝ) / 2 ^ r) (N := N) (P := ∑ e, price4 C lo hi e)
    (H := (B : ℝ) / 2 ^ r / 128) hN hμN hμM hsteps h5
    (by
      have hl2 : Real.log 2 ≤ 1 := by
        have := Real.log_two_lt_d9
        linarith
      have := mul_le_mul_of_nonneg_left hl2 (show (0 : ℝ) ≤ (B : ℝ) / 2 ^ r / 128 by positivity)
      linarith)
  exact lt_of_le_of_lt hcore hlt

/-! ## Pure inequalities -/

theorem z_le (z : ℕ) {bR σ Kz : ℝ} (hb : 1 ≤ bR) (hσ : 1 ≤ σ) (hK : 2 * Kz ≤ bR)
    (hz : (2 : ℝ) ^ z ≤ 2 * (Kz * bR ^ 4 * σ)) :
    (z : ℝ) ≤ 5 * (Real.logb 2 bR + Real.logb 2 σ) := by
  have hb0 : 0 < bR := by linarith
  have hσ0 : 0 < σ := by linarith
  have h2s : (2 : ℝ) ^ (Real.logb 2 bR + Real.logb 2 σ) = bR * σ := by
    rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hb0,
      Real.rpow_logb two_pos (by norm_num) hσ0]
  have h : (2 : ℝ) ^ (z : ℝ) ≤ (2 : ℝ) ^ (5 * (Real.logb 2 bR + Real.logb 2 σ)) := by
    rw [Real.rpow_natCast, mul_comm 5, Real.rpow_mul (by norm_num), h2s,
      show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have h1 : σ ≤ σ ^ 5 := le_self_pow₀ hσ (by norm_num)
    have h2 : 2 * Kz * (bR ^ 4 * σ) ≤ bR * (bR ^ 4 * σ) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    calc (2 : ℝ) ^ z ≤ 2 * (Kz * bR ^ 4 * σ) := hz
      _ = 2 * Kz * (bR ^ 4 * σ) := by ring
      _ ≤ bR * (bR ^ 4 * σ) := h2
      _ = bR ^ 5 * σ := by ring
      _ ≤ bR ^ 5 * σ ^ 5 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (bR * σ) ^ 5 := by ring
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h

theorem w_le (w b : ℕ) {x Kw : ℝ} (hw : (2 : ℝ) ^ w ≤ 2 * (Kw * (b : ℝ) ^ 2))
    (hF : 2 * Kw * (b : ℝ) ^ 2 ≤ ((2 : ℝ) ^ b) ^ x) : (w : ℝ) ≤ x * b := by
  have h : (2 : ℝ) ^ (w : ℝ) ≤ (2 : ℝ) ^ (x * b) := by
    rw [Real.rpow_natCast, ← thm2_rpow_eq]
    linarith
  exact (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h

theorem hub_le {h lo2 M bR σ Kz Kw c₀ μ Zp S : ℝ} (hh : 0 ≤ h) (hlo : 0 < lo2) (hσ : 0 < σ)
    (hb : 0 < bR) (hc₀ : 0 < c₀) (hKw : 0 < Kw)
    (h1 : h * (Zp * lo2) ≤ S) (hS : S ≤ M * bR * σ) (hZ : Kz * bR ^ 4 * σ ≤ Zp)
    (hU2 : c₀ * M ≤ μ * lo2 * (2 * Kw * bR ^ 3)) (hKz : 256 * Kw ≤ c₀ * Kz) :
    h ≤ μ / 128 := by
  have e1 : h * (Kz * bR ^ 4 * σ * lo2) ≤ M * bR * σ :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hZ hlo.le) hh).trans (h1.trans hS)
  have e2 : (h * Kz * bR ^ 3 * lo2) * (bR * σ) ≤ M * (bR * σ) := by
    calc (h * Kz * bR ^ 3 * lo2) * (bR * σ) = h * (Kz * bR ^ 4 * σ * lo2) := by ring
      _ ≤ M * bR * σ := e1
      _ = M * (bR * σ) := by ring
  have e3 : h * Kz * bR ^ 3 * lo2 ≤ M := le_of_mul_le_mul_right e2 (by positivity)
  have e4 : (c₀ * Kz * h) * (lo2 * bR ^ 3) ≤ (2 * Kw * μ) * (lo2 * bR ^ 3) := by
    calc (c₀ * Kz * h) * (lo2 * bR ^ 3) = c₀ * (h * Kz * bR ^ 3 * lo2) := by ring
      _ ≤ c₀ * M := mul_le_mul_of_nonneg_left e3 hc₀.le
      _ ≤ μ * lo2 * (2 * Kw * bR ^ 3) := hU2
      _ = (2 * Kw * μ) * (lo2 * bR ^ 3) := by ring
  have e5 : c₀ * Kz * h ≤ 2 * Kw * μ := le_of_mul_le_mul_right e4 (by positivity)
  have e6 : 256 * Kw * h ≤ c₀ * Kz * h := mul_le_mul_of_nonneg_right hKz hh
  have e7 : (128 * h) * (2 * Kw) ≤ μ * (2 * Kw) := by linarith
  have e8 : 128 * h ≤ μ := le_of_mul_le_mul_right e7 (by positivity)
  linarith

theorem live_budget {μ lo M bR Kw C₀ LQ l2 lQ : ℝ} (hμ : 0 ≤ μ) (hlo : 1 ≤ lo) (hb : 1 ≤ bR)
    (hC₀ : 0 < C₀) (hl2 : 0 ≤ l2) (hlQ : 0 ≤ lQ) (hLQ : LQ = l2 + lQ)
    (hU1 : μ * (lo ^ 2 * bR ^ 3 * Kw) ≤ C₀ * M) (hKw : 768 * C₀ * LQ ≤ Kw) :
    bR ^ 2 * (3 * μ * bR) * l2 + (1 + lo) ^ 2 * (bR ^ 2 * (3 * μ * bR)) * lQ ≤ M / 64 := by
  have hsq := d5n_sq lo hlo
  have hX : 0 ≤ μ * lo ^ 2 * bR ^ 3 := by positivity
  have e1 : 768 * C₀ * LQ * (μ * lo ^ 2 * bR ^ 3) ≤ Kw * (μ * lo ^ 2 * bR ^ 3) :=
    mul_le_mul_of_nonneg_right hKw hX
  have e2 : C₀ * (768 * LQ * (μ * lo ^ 2 * bR ^ 3)) ≤ C₀ * M := by
    calc C₀ * (768 * LQ * (μ * lo ^ 2 * bR ^ 3)) = 768 * C₀ * LQ * (μ * lo ^ 2 * bR ^ 3) := by ring
      _ ≤ Kw * (μ * lo ^ 2 * bR ^ 3) := e1
      _ = μ * (lo ^ 2 * bR ^ 3 * Kw) := by ring
      _ ≤ C₀ * M := hU1
  have e3 : 768 * LQ * (μ * lo ^ 2 * bR ^ 3) ≤ M := le_of_mul_le_mul_left e2 hC₀
  have hY : 0 ≤ 3 * μ * bR ^ 3 := by positivity
  have e4 : 3 * μ * bR ^ 3 * l2 ≤ 3 * μ * bR ^ 3 * (4 * lo ^ 2) * l2 := by
    have : (1 : ℝ) ≤ 4 * lo ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_left this (mul_nonneg hY hl2)
    linarith
  have e5 : (1 + lo) ^ 2 * (3 * μ * bR ^ 3) * lQ ≤ 4 * lo ^ 2 * (3 * μ * bR ^ 3) * lQ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hY) hlQ
  have e6 : bR ^ 2 * (3 * μ * bR) * l2 + (1 + lo) ^ 2 * (bR ^ 2 * (3 * μ * bR)) * lQ =
      3 * μ * bR ^ 3 * l2 + (1 + lo) ^ 2 * (3 * μ * bR ^ 3) * lQ := by ring
  have e7 : 3 * μ * bR ^ 3 * (4 * lo ^ 2) * l2 + 4 * lo ^ 2 * (3 * μ * bR ^ 3) * lQ =
      12 * LQ * (μ * lo ^ 2 * bR ^ 3) := by
    rw [hLQ]
    ring
  linarith

/-- Lower bound on `μ` when `2 ^ r ≤ M ^ (1 - α)`. -/
theorem mu_lower {b B r : ℕ} {α c₀ : ℝ} (hb : 1 ≤ b) (hr : (r : ℝ) ≤ (1 - α) * b)
    (hB1 : c₀ * 2 ^ b / b ≤ B) :
    c₀ * ((2 : ℝ) ^ b) ^ α / b ≤ (B : ℝ) / 2 ^ r := by
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  have hM : (0 : ℝ) < 2 ^ b := by positivity
  have hT1 : (2 : ℝ) ^ r ≤ ((2 : ℝ) ^ b) ^ (1 - α) := by
    rw [thm2_rpow_eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hr
  have hsplit : ((2 : ℝ) ^ b) ^ α * ((2 : ℝ) ^ b) ^ (1 - α) = 2 ^ b := by
    rw [thm2_rpow_split _ hM α 1, Real.rpow_one]
  have hY : (0 : ℝ) < ((2 : ℝ) ^ b) ^ (1 - α) := by positivity
  have hT : (0 : ℝ) < 2 ^ r := by positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have e1 : c₀ * ((2 : ℝ) ^ b) ^ α / b =
      (c₀ * (((2 : ℝ) ^ b) ^ α * ((2 : ℝ) ^ b) ^ (1 - α)) / b) / ((2 : ℝ) ^ b) ^ (1 - α) := by
    field_simp
  rw [e1, hsplit]
  exact (div_le_div_of_nonneg_right hB1 hY.le).trans (div_le_div_of_nonneg_left hB0 hT hT1)

end Thm2

end

end SelectiveLookup
