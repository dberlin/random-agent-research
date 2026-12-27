module

public import Thm2_PricesBound

@[expose] public section

namespace SelectiveLookup.Thm2.Prices

open Finset Filter
open scoped Classical NNReal

noncomputable section

variable {b B : ℕ} (C : Circuit b B 4)

/-- Charge each reached nonhub its own price once. Distinct gates have distinct
witnesses even if several positions have the same source. -/
theorem surcharge (d : ℕ → ℝ≥0) (H : Finset ℕ) (π : PA b B) (R : Finset (Fin B)) :
    ∑ i ∈ (range (C.width 1)).filter (fun i =>
      knownSrc C (liveGates C π R) (HubOf H) 2 1 i = true), (d i : ℝ) ≤
      ∑ e ∈ liveWires C π R, extra d H (dest C e) := by
  let G := (range (C.width 1)).filter (fun i =>
    knownSrc C (liveGates C π R) (HubOf H) 2 1 i = true)
  have hex : ∀ i ∈ G, ∃ e ∈ liveWires C π R, dest C e = some i ∧ i ∉ H := by
    intro i hi
    obtain ⟨hw, hk⟩ := mem_filter.1 hi
    obtain ⟨hn, e, h1, h2, s, hs, he⟩ := Wires4.known_two_one (mem_range.1 hw) hk
    exact ⟨e, mem_liveWires.2 ⟨s, hs, he⟩, by simp [dest, h1, h2], by simpa [HubOf] using hn⟩
  have hn : ∀ e, 0 ≤ extra d H (dest C e) := by
    intro e
    cases dest C e with
    | none => exact le_rfl
    | some i => simp only [extra]; split <;> positivity
  change ∑ i ∈ G, (d i : ℝ) ≤ _
  rcases G.eq_empty_or_nonempty with h | ⟨i, hi⟩
  · rw [h, sum_empty]; exact sum_nonneg fun e _ => hn e
  obtain ⟨e, -⟩ := hex i hi
  have : Nonempty (PinIx C) := ⟨e⟩
  choose! f hf using hex
  calc ∑ i ∈ G, (d i : ℝ) = ∑ e ∈ G.image f, extra d H (dest C e) := by
          rw [sum_image (show Set.InjOn f G from fun i hi j hj he =>
            Option.some.inj (((hf i hi).2.1.symm.trans (congrArg (dest C) he)).trans (hf j hj).2.1))]
          exact sum_congr rfl fun i hi => by simp [extra, (hf i hi).2.1, (hf i hi).2.2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (by
      intro e he
      obtain ⟨i, hi, rfl⟩ := mem_image.1 he
      exact (hf i hi).1) (fun e _ _ => hn e)

def common (K : ℝ≥0) (_ : PinIx C) : ℝ≥0 := ⟨Real.log 2 + K,
  add_nonneg (Real.log_nonneg (by norm_num)) K.2⟩

def degree (K : ℝ≥0) (i : ℕ) : ℝ≥0 := K * degTo C 1 i

theorem physical_totals (K : ℝ≥0) :
    total C (common C K) = C.outWires 0 * (Real.log 2 + (K : ℝ)) ∧
    upper C (degree C K) = (K : ℝ) * reach C 1 := by
  constructor
  · unfold total common
    rw [sum_const, nsmul_eq_mul, Wires4.card_src]
    rfl
  · simp [upper, degree, reach, mul_sum]

theorem physical_live (K : ℝ≥0) (H : Finset ℕ) (π : PA b B) (R : Finset (Fin B)) :
    ∑ e ∈ liveWires C π R, cost C (common C K) (degree C K) H e =
      (liveWires C π R).card * (Real.log 2 + (K : ℝ)) +
        K * ((∑ e ∈ liveWires C π R, dterm C H e : ℕ) : ℝ) := by
  unfold cost common
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum, mul_sum]
  refine congrArg (fun x => (liveWires C π R).card * (Real.log 2 + (K : ℝ)) + x) ?_
  exact sum_congr rfl fun e _ => by
    by_cases h : (e.1 : ℕ) = 1 <;> by_cases hg : (e.2.1 : ℕ) ∈ H <;>
      simp [dterm, dest, extra, degree, h, hg]

def pinRate (q : ℕ) : ℝ≥0 := ⟨Real.log ((max 4 q : ℕ) : ℝ), Real.log_nonneg (by
  exact_mod_cast (show 1 ≤ max 4 q by omega))⟩

theorem physical_valid (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q) :
    Valid C (common C (pinRate q)) (degree C (pinRate q)) q := by
  intro H _ π X hX R
  obtain ⟨P, hP, hmem⟩ := CubeBound.cube_count_live C hC q hq π X hX R (HubOf H)
  refine ⟨P, ?_, hmem⟩
  have h1 : (P.card : ℝ) ≤ ((2 ^ (liveGates C π R).card *
      (max 4 q) ^ knownTotal C (liveGates C π R) (HubOf H) * 2 ^ hubTotal C (HubOf H) *
        outOpts C (cubeOf (freeBits π R) X) : ℕ) : ℝ) := by exact_mod_cast hP
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
  have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hQ : (0 : ℝ) < ((max 4 q : ℕ) : ℝ) := by exact_mod_cast (show 0 < max 4 q by omega)
  have hout : (q : ℝ) + 2 ^ (freeBits π R).card + 1 ≤ (q + 2) * 2 ^ (freeBits π R).card := by
    have ht : (1 : ℝ) ≤ 2 ^ (freeBits π R).card := one_le_pow₀ (by norm_num)
    nlinarith [mul_nonneg hq0 (sub_nonneg.2 ht)]
  refine h1.trans ((mul_le_mul_of_nonneg_left ((CubeBound.outOpts_le C hC q hq _ X).trans
    (mul_le_mul_of_nonneg_left hout (Real.exp_pos _).le)) (by positivity)).trans ?_)
  rw [physical_live, Depth4.pow_eq_exp (by norm_num : (0 : ℝ) < 2), Depth4.pow_eq_exp hQ,
    Depth4.pow_eq_exp (by norm_num : (0 : ℝ) < 2), Depth4.pow_eq_exp (by norm_num : (0 : ℝ) < 2),
    ← Real.exp_log (show 0 < (q : ℝ) + 2 by positivity)]
  simp only [← Real.exp_add, Real.log_exp, Real.exp_le_exp]
  have hl : ((liveGates C π R).card : ℝ) ≤ (liveWires C π R).card :=
    Nat.cast_le.2 (Wires4.card_live_le C π R)
  have hh : (hubTotal C (HubOf H) : ℝ) ≤ H.card := Nat.cast_le.2 (hubTotal_le C H)
  have hk := (Nat.cast_le (α := ℝ)).2 (knownTotal_le_sum C hC H π R)
  rw [Nat.cast_add] at hk
  have hK : 0 ≤ Real.log ((max 4 q : ℕ) : ℝ) := (pinRate q).2
  rw [show (pinRate q : ℝ) = Real.log ((max 4 q : ℕ) : ℝ) from rfl]
  linarith [mul_le_mul_of_nonneg_right hl hl2, mul_le_mul_of_nonneg_right hh hl2,
    mul_le_mul_of_nonneg_right hk hK]

/-- The exact physical specialization, before absorbing constants into Ω. -/
theorem physical (a c c₀ C₀ : ℝ) (ha : 0 < a) (hac : a < c) (hc1 : c < 1)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (q : ℕ) :
    ∃ κ > (0 : ℝ), ∃ b₀ : ℕ, ∀ b ≥ b₀, ∀ B : ℕ,
      c₀ * 2 ^ b / b ≤ B → (B : ℝ) ≤ C₀ * 2 ^ b / b →
      ∀ C : Circuit b B 4, C.WF → C.GroupOrderLe q →
        C.outputCost ≤ 1 / 16 * 2 ^ b → Real.exp (-((2 : ℝ) ^ b) ^ a) ≤ C.corr →
        κ * 2 ^ b * b ≤ (C.outWires 0 : ℝ) *
          (b * ((2 : ℝ) ^ b) ^ (c - 1) * (Real.log 2 + (pinRate q : ℝ)) +
            Real.log (1 + (pinRate q : ℝ) * reach C 1 / 2 ^ b)) := by
  obtain ⟨κ, hk, b₀, hb⟩ := nonuniform a c c₀ C₀ ha hac hc1 hc₀ hC₀ q
  refine ⟨κ, hk, b₀, ?_⟩
  intro b h B hlo hhi C hC hq hL hc
  have hp := hb b h B hlo hhi C _ _ (physical_valid C hC q hq) hL hc
  obtain ⟨hA, hR⟩ := physical_totals C (pinRate q)
  rw [hA, hR] at hp
  exact hp.trans_eq (by ring)

end
end SelectiveLookup.Thm2.Prices

#print axioms SelectiveLookup.Thm2.Prices.surcharge
#print axioms SelectiveLookup.Thm2.Prices.physical_totals
#print axioms SelectiveLookup.Thm2.Prices.physical_live
#print axioms SelectiveLookup.Thm2.Prices.physical_valid
#print axioms SelectiveLookup.Thm2.Prices.physical
