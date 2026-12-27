module

public import LookupFinite

@[expose] public section

namespace PrimeLookup

open Finset Filter MeasureTheory
open scoped BigOperators Topology

noncomputable section

universe u

section Schedule

theorem lookupBlocks_half (b : ℕ) : lookupBlocks b / 2 = 2 ^ b / (2 * b) := by
  unfold lookupBlocks
  omega

theorem lookupBlocks_pos (b : ℕ) : 0 < lookupBlocks b := by
  unfold lookupBlocks
  omega

theorem lookupBlocks_le {b : ℕ} (hb : 1 ≤ b) : lookupBlocks b ≤ 2 * 2 ^ b := by
  unfold lookupBlocks
  have h3 : 2 * (2 ^ b / (2 * b)) ≤ 2 ^ b :=
    (Nat.mul_le_mul_right (2 ^ b / (2 * b)) (by omega : 2 ≤ 2 * b)).trans (Nat.mul_div_le _ _)
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  omega

/-- Eventually the number of formal mixing steps `⌊B/2⌋/p` exceeds `b²`. -/
theorem eventually_sq_le_steps (p : ℕ) [NeZero p] :
    ∀ᶠ b in atTop, b * b ≤ lookupBlocks b / 2 / p := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 3 (one_lt_two : (1 : ℝ) < 2)).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * p)))
  filter_upwards [h, eventually_ge_atTop 1] with b hb hb1
  rw [lookupBlocks_half, Nat.div_div_eq_div_mul, Nat.le_div_iff_mul_le (by positivity)]
  have hr : (2 * p : ℝ) * (b : ℝ) ^ 3 < (2 : ℝ) ^ b := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hb
    linarith
  have hn : 2 * p * b ^ 3 < 2 ^ b := by exact_mod_cast hr
  calc b * b * (2 * b * p) = 2 * p * b ^ 3 := by ring
    _ ≤ 2 ^ b := hn.le

/-- The exceptional error is negligible against any fixed power of the table size. -/
theorem finiteError_small (p k : ℕ) [NeZero p] :
    Tendsto (fun b => finiteError p b (lookupBlocks b) (lookupBlocks b / 2) *
      ((2 : ℝ) * 2 ^ b) ^ k) atTop (𝓝 0) := by
  set ρ : ℝ := 1 - (3 / 16 : ℝ) ^ p with hρ
  have hρ0 : 0 ≤ ρ := tiltBase_nonneg p
  have hρ1 : ρ < 1 := tiltBase_lt_one p
  have hsmall := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).eventually
    (gt_mem_nhds (by positivity : (0 : ℝ) < 1 / (2 * 2 ^ k)))
  -- the exponential term
  have hx : Tendsto (fun b : ℕ => (2 : ℝ) ^ b / 8) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_div_const (by norm_num)
  have hexp : Tendsto (fun b : ℕ => (16 : ℝ) ^ k * (((2 : ℝ) ^ b / 8) ^ k *
      Real.exp (-((2 : ℝ) ^ b / 8)))) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hx).const_mul ((16 : ℝ) ^ k)
  have hgeo : Tendsto (fun b : ℕ => (2 : ℝ) ^ k * (1 / 2) ^ b) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ((2 : ℝ) ^ k)
  have hup := (hgeo.const_mul 4).add (hexp.const_mul 8)
  rw [mul_zero, mul_zero, add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards with b
    unfold finiteError
    have := tiltDecay_nonneg p (lookupBlocks b / 2)
    have := tiltDecay_nonneg p (lookupBlocks b)
    positivity
  filter_upwards [eventually_sq_le_steps p, hsmall] with b hbb hρb
  have hdec : tiltDecay p (lookupBlocks b / 2) ≤ ρ ^ b ^ 2 := by
    unfold tiltDecay
    rw [sq]
    exact pow_le_pow_of_le_one hρ0 hρ1.le hbb
  have hdec2 : tiltDecay p (lookupBlocks b) ≤ ρ ^ b ^ 2 :=
    (tiltDecay_anti p (Nat.div_le_self _ 2)).trans hdec
  have hpow : ((2 : ℝ) * 2 ^ b) ^ k = 2 ^ k * ((2 : ℝ) ^ k) ^ b := by
    rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm b k]
  have hρk : ρ ^ b * 2 ^ k ≤ 1 / 2 := by
    rw [lt_div_iff₀ (by positivity)] at hρb
    linarith
  have hgeo' : ρ ^ b ^ 2 * ((2 : ℝ) * 2 ^ b) ^ k ≤ 2 ^ k * (1 / 2) ^ b := by
    rw [hpow, sq, pow_mul]
    calc (ρ ^ b) ^ b * (2 ^ k * ((2 : ℝ) ^ k) ^ b) = 2 ^ k * (ρ ^ b * 2 ^ k) ^ b := by
          rw [mul_pow]; ring
      _ ≤ 2 ^ k * (1 / 2) ^ b :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρk b) (by positivity)
  have hexp' : Real.exp (-(2 : ℝ) ^ b / 8) * ((2 : ℝ) * 2 ^ b) ^ k =
      (16 : ℝ) ^ k * (((2 : ℝ) ^ b / 8) ^ k * Real.exp (-((2 : ℝ) ^ b / 8))) := by
    have h16 : (2 * 2 ^ b : ℝ) = 16 * (2 ^ b / 8) := by ring
    rw [neg_div, h16, mul_pow]
    ring
  have hP : 0 ≤ ((2 : ℝ) * 2 ^ b) ^ k := by positivity
  unfold finiteError
  have e1 := mul_le_mul_of_nonneg_right hdec hP
  have e2 := mul_le_mul_of_nonneg_right hdec2 hP
  calc (2 * tiltDecay p (lookupBlocks b / 2) + 2 * tiltDecay p (lookupBlocks b) +
        8 * Real.exp (-(2 : ℝ) ^ b / 8)) * ((2 : ℝ) * 2 ^ b) ^ k
      = 2 * (tiltDecay p (lookupBlocks b / 2) * ((2 : ℝ) * 2 ^ b) ^ k) +
        2 * (tiltDecay p (lookupBlocks b) * ((2 : ℝ) * 2 ^ b) ^ k) +
        8 * (Real.exp (-(2 : ℝ) ^ b / 8) * ((2 : ℝ) * 2 ^ b) ^ k) := by ring
    _ ≤ 4 * (2 ^ k * (1 / 2) ^ b) + 8 * ((16 : ℝ) ^ k *
        (((2 : ℝ) ^ b / 8) ^ k * Real.exp (-((2 : ℝ) ^ b / 8)))) := by
      rw [hexp']
      linarith

end Schedule

section Circuit

variable {p b q s : ℕ} {es : List ℕ+}

/-- A circuit with no charged bottom wire has a constant output. -/
theorem ScheduledCircuit.out_eq_of_cost (V : ScheduledCircuit b p q (s + 1) es)
    (h : V.cost = 0) (w w' : ScheduledInput b) : V.out w = V.out w' := by
  have hE : IsEmpty (Σ g, V.J g) :=
    Fintype.card_eq_zero_iff.mp (by unfold ScheduledCircuit.cost at h; exact_mod_cast h)
  have hg : ∀ g, (fun a => (V.W ⟨g, a⟩).eval w.1 w.2) = (fun a => (V.W ⟨g, a⟩).eval w'.1 w'.2) :=
    fun g => funext fun a => (hE.false ⟨g, a⟩).elim
  unfold ScheduledCircuit.out physicalOutput
  simp only [hg]

/-- Covariance with an event read off a constant output vanishes. -/
theorem cov_of_cost (V : ScheduledCircuit b p q (s + 1) es) (h : V.cost = 0)
    (F : ScheduledInput b → ℝ) (φ : ℝ → ℝ) :
    (𝔼 w, (F w - 𝔼 w', F w') * φ (V.out w)) = 0 := by
  obtain ⟨w₀⟩ : Nonempty (ScheduledInput b) := inferInstance
  have hc : ∀ w, φ (V.out w) = φ (V.out w₀) := fun w => by rw [V.out_eq_of_cost h w w₀]
  simp only [hc, ← Finset.expect_mul, Finset.expect_sub_distrib, Fintype.expect_const, sub_self,
    zero_mul]

theorem ScheduledCircuit.one_le_cost (V : ScheduledCircuit b p q (s + 1) es)
    (h : V.cost ≠ 0) : 1 ≤ V.cost := by
  unfold ScheduledCircuit.cost at h ⊢
  have : Fintype.card (Σ g, V.J g) ≠ 0 := by exact_mod_cast h
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

theorem ScheduledCircuit.cost_nonneg (V : ScheduledCircuit b p q (s + 1) es) : 0 ≤ V.cost :=
  Nat.cast_nonneg _

end Circuit

/-- The constant `C₃ = 2 tiltCap² c₁ (2r)^r` of the covariance inequality. -/
def finiteConst (p q s r : ℕ) : ℝ := 2 * tiltCap p ^ 2 * finiteCost p (s + 1) q * (2 * r) ^ r

theorem finiteConst_pos {p q s r : ℕ} (hp : p.Prime) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    0 < finiteConst p q s r := by
  have h1 := finiteCost_pos (e := s + 1) hp hq
  have h2 : 0 < tiltCap p := by
    have := hp.pos
    unfold tiltCap
    positivity
  have h3 : (0 : ℝ) < r := by exact_mod_cast hr
  unfold finiteConst
  positivity

private theorem core_bound {T c1 K r W D B M α : ℝ} {n : ℕ} (hT : 0 ≤ T) (hc1 : 0 ≤ c1)
    (hK0 : 0 ≤ K) (hK : K ≤ r) (hW : 0 ≤ W) (hB : 0 < B) (hD : B / 2 ≤ D) (hM : 0 < M)
    (hα : 0 ≤ α) :
    2 * T * Real.sqrt (c1 * (K * W / D) ^ n * α / (2 * M)) ≤
      Real.sqrt (2 * T ^ 2 * c1 * (2 * r) ^ n * ((W / B) ^ n / M)) * Real.sqrt α := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hr0 : 0 ≤ r := hK0.trans hK
  have hx : K * W / D ≤ 2 * r * (W / B) := by
    rw [div_le_iff₀ hD0]
    have h1 : K * W ≤ r * W := mul_le_mul_of_nonneg_right hK hW
    have h2 : r * W ≤ 2 * r * (W / B) * D := by
      have : 2 * r * (W / B) * D = r * W * (2 * D / B) := by field_simp
      rw [this]
      have h3 : 1 ≤ 2 * D / B := by rw [le_div_iff₀ hB]; linarith
      nlinarith [mul_nonneg hr0 hW]
    linarith
  have hpow : (K * W / D) ^ n ≤ (2 * r) ^ n * (W / B) ^ n := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hx n
  rw [← Real.sqrt_mul (by positivity)]
  have hl : 2 * T * Real.sqrt (c1 * (K * W / D) ^ n * α / (2 * M)) =
      Real.sqrt ((2 * T) ^ 2 * (c1 * (K * W / D) ^ n * α / (2 * M))) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hl]
  apply Real.sqrt_le_sqrt
  have e1 : (2 * T) ^ 2 * (c1 * (K * W / D) ^ n * α / (2 * M)) =
      (2 * T ^ 2 * c1 * α / M) * (K * W / D) ^ n := by field_simp
  have e2 : 2 * T ^ 2 * c1 * (2 * r) ^ n * ((W / B) ^ n / M) * α =
      (2 * T ^ 2 * c1 * α / M) * ((2 * r) ^ n * (W / B) ^ n) := by field_simp
  rw [e1, e2]
  exact mul_le_mul_of_nonneg_left hpow (by positivity)

variable {p b q : ℕ}

/-- **Covariance inequality** of the proof of Theorem 6 for a scheduled circuit:
`|𝔼[(F - ν) I]| ≤ √(C₃ (W/B)^r / M) √α + ε_b` for every `[0,1]`-valued event `I = φ(out)`,
where `ε_b` is exponentially small in the number of addresses. -/
theorem scheduledCore [NeZero p] (hp : p.Prime) (hq : 4 ≤ q) (a : ℕ+) (es : List ℕ+) (s : ℕ)
    (V : ScheduledCircuit b p q (s + 1) (a :: es)) (φ : ℝ → ℝ) (hφ0 : ∀ z, 0 ≤ φ z)
    (hφ1 : ∀ z, φ z ≤ 1) (target : ZMod p → ℝ) (htarget : ∀ z, |target z| ≤ 1) :
    |𝔼 w : ScheduledInput b, (target (scheduledSum w) -
        𝔼 w' : ScheduledInput b, target (scheduledSum w')) * φ (V.out w)| ≤
      Real.sqrt (finiteConst p q s (lookupExponent p (a :: es) s) *
        ((V.cost / lookupBlocks b) ^ (lookupExponent p (a :: es) s) / (2 : ℝ) ^ b)) *
        Real.sqrt (𝔼 w : ScheduledInput b, φ (V.out w)) +
      finiteError p b (lookupBlocks b) (lookupBlocks b / 2) := by
  set r := lookupExponent p (a :: es) s
  have hr : 1 ≤ r := le_max_left _ _
  have hd : lookupDegree p (a :: es) (s + 1 - 1) ≤ r := le_max_right _ _
  have ht : lookupBlocks b / 2 ≤ Fintype.card (Fin (lookupBlocks b)) := by
    rw [Fintype.card_fin]; exact Nat.div_le_self _ _
  have h := physicalCovariance (I := Fin (lookupBlocks b)) hp (by omega : 1 ≤ q) hr hd ht
    V.W V.F (fun g => (V.lower g).budget hq) V.test V.wt V.S V.offset V.f V.upper
    φ hφ0 hφ1 target htarget
  rw [Fintype.card_fin] at h
  refine h.trans (add_le_add_left ?_ _)
  have hB : (0 : ℝ) < lookupBlocks b := by exact_mod_cast lookupBlocks_pos b
  have hD : (lookupBlocks b : ℝ) / 2 ≤ ((lookupBlocks b - lookupBlocks b / 2 + 1 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show lookupBlocks b ≤ (lookupBlocks b - lookupBlocks b / 2 + 1) * 2 by omega)
  have hα : 0 ≤ 𝔼 w : ScheduledInput b, φ (V.out w) := Finset.expect_nonneg fun _ _ => hφ0 _
  unfold finiteConst
  exact core_bound (tiltCap_nonneg p) (finiteCost_pos hp (by omega)).le
    ((zero_le_one).trans (one_le_lookupK hr)) (lookupK_le hr) (V.cost_nonneg) hB hD
    (by positivity) hα

/-- `|ν - μ|` is exponentially small. -/
theorem scheduled_bias [NeZero p] (target : ZMod p → ℝ) (htarget : ∀ z, |target z| ≤ 1) :
    |(𝔼 w : ScheduledInput b, target (scheduledSum w)) - 𝔼 z, target z| ≤
      finiteError p b (lookupBlocks b) (lookupBlocks b / 2) := by
  have h := (covariance_le (U := Fin b → Bool) (I := Fin (lookupBlocks b)) target htarget ∅
    (fun _ _ => 1) (fun _ _ => zero_le_one) (fun _ _ => le_rfl) le_rfl
    (fun i hi => absurd hi (Finset.notMem_empty i))).2
  have hcard : (Fintype.card (Fin b → Bool) : ℝ) = (2 : ℝ) ^ b := by
    simp [Fintype.card_bool, Fintype.card_fin]
  rw [hcard, Fintype.card_fin] at h
  refine h.trans ?_
  unfold finiteError
  have := tiltDecay_nonneg p (lookupBlocks b / 2)
  have := Real.exp_pos (-(2 : ℝ) ^ b / 8)
  linarith

/-- Coin selection for the randomized part: some coin fixing has covariance at least
`2δ(1 - ν²)` with the centred target. -/
theorem exists_coin_cov {Ω ι : Type*} [Fintype Ω] [Nonempty Ω] [MeasurableSpace ι]
    (μ : Measure ι) [IsProbabilityMeasure μ] (F : Ω → ℝ) (hF : ∀ x, |F x| = 1)
    (V : ι → Ω → ℝ) (hV : ∀ i x, |V i x| = 1) (hm : ∀ x, MeasurableSet {i | V i x ≠ F x})
    {δ : ℝ} (herr : ∀ x, μ.real {i | V i x ≠ F x} ≤ 1 / 2 - δ) :
    ∃ i, 2 * δ * (1 - (𝔼 x, F x) ^ 2) ≤ 𝔼 x, (F x - 𝔼 y, F y) * V i x := by
  set ν := 𝔼 x, F x
  have hν : |ν| ≤ 1 := (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun x _ => (hF x).le)
  have hpt (x : Ω) : Integrable (fun i => V i x) μ ∧ 2 * δ ≤ F x * ∫ i, V i x ∂μ := by
    let S := {i | V i x ≠ F x}
    have e : (fun i => V i x) = fun i => F x - S.indicator (fun _ => 2 * F x) i := by
      funext i
      rcases (abs_eq zero_le_one).mp (hF x) with a | a <;>
        rcases (abs_eq zero_le_one).mp (hV i x) with b | b <;>
        norm_num [Set.indicator, S, a, b]
    have hi := (integrable_const (μ := μ) (2 * F x)).indicator (hm x)
    rw [e]
    refine ⟨(integrable_const _).sub hi, ?_⟩
    rw [integral_sub (integrable_const _) hi, integral_const, integral_indicator_const _ (hm x)]
    simp only [probReal_univ, smul_eq_mul]
    have hx := herr x
    rcases (abs_eq zero_le_one).mp (hF x) with a | a <;> rw [a] at hx ⊢ <;> linarith
  have hi (x : Ω) (_ : x ∈ univ) := (hpt x).1.const_mul (F x - ν)
  let C := fun i => 𝔼 x, (F x - ν) * V i x
  have hci : Integrable C μ := by
    simp only [C, Fintype.expect_eq_sum_div_card]
    exact (integrable_finsetSum univ hi).div_const _
  have low : 2 * δ * (1 - ν ^ 2) ≤ ∫ i, C i ∂μ := by
    simp only [C, Fintype.expect_eq_sum_div_card, integral_div, integral_finsetSum univ hi,
      integral_const_mul]
    rw [← Fintype.expect_eq_sum_div_card]
    have hpt2 : ∀ x, 2 * δ * (1 - ν * F x) ≤ (F x - ν) * ∫ i, V i x ∂μ := by
      intro x
      have hF2 : F x ^ 2 = 1 := by
        rcases (abs_eq zero_le_one).mp (hF x) with a | a <;> rw [a] <;> norm_num
      have hnu : 0 ≤ 1 - ν * F x := by
        have : |ν * F x| ≤ 1 := by rw [abs_mul, hF x, mul_one]; exact hν
        linarith [le_abs_self (ν * F x)]
      have e : (F x - ν) * ∫ i, V i x ∂μ = (1 - ν * F x) * (F x * ∫ i, V i x ∂μ) := by
        linear_combination (ν * ∫ i, V i x ∂μ) * hF2
      rw [e, mul_comm (2 * δ)]
      exact mul_le_mul_of_nonneg_left (hpt x).2 hnu
    calc 2 * δ * (1 - ν ^ 2) = 𝔼 x, 2 * δ * (1 - ν * F x) := by
          rw [← Finset.mul_expect, Finset.expect_sub_distrib, Fintype.expect_const,
            ← Finset.mul_expect]
          ring
      _ ≤ _ := Finset.expect_le_expect fun x _ => hpt2 x
  obtain ⟨i, hi⟩ := exists_integral_le hci
  exact ⟨i, low.trans hi⟩

/-- Absorbing the exceptional error: eventually, for every positive cost, `ε_b` is at
most both `Y` and `Y²`, where `Y² = C₃ (W/B)^r / M`; also `ε_b ≤ 1/(2p)`. -/
theorem eventually_absorb [NeZero p] {C3 : ℝ} (hC3 : 0 < C3) (r : ℕ) :
    ∀ᶠ b in atTop, 0 ≤ finiteError p b (lookupBlocks b) (lookupBlocks b / 2) ∧
      finiteError p b (lookupBlocks b) (lookupBlocks b / 2) ≤ 1 / (2 * p) ∧
      ∀ W : ℝ, 1 ≤ W →
        finiteError p b (lookupBlocks b) (lookupBlocks b / 2) ≤
          Real.sqrt (C3 * ((W / lookupBlocks b) ^ r / (2 : ℝ) ^ b)) ∧
        finiteError p b (lookupBlocks b) (lookupBlocks b / 2) ≤
          Real.sqrt (C3 * ((W / lookupBlocks b) ^ r / (2 : ℝ) ^ b)) ^ 2 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  set η : ℝ := min (min 1 C3) (1 / (2 * p))
  have hη : 0 < η := lt_min (lt_min one_pos hC3) (by positivity)
  filter_upwards [(finiteError_small p (r + 1)).eventually (gt_mem_nhds hη),
    eventually_ge_atTop 1] with b hε hb1
  set ε := finiteError p b (lookupBlocks b) (lookupBlocks b / 2)
  set B : ℝ := (lookupBlocks b : ℝ)
  have hε0 : 0 ≤ ε := by
    unfold ε finiteError
    have := tiltDecay_nonneg p (lookupBlocks b / 2)
    have := tiltDecay_nonneg p (lookupBlocks b)
    positivity
  have hB1 : 1 ≤ B := by unfold B; exact_mod_cast lookupBlocks_pos b
  have hB2 : B ≤ 2 * 2 ^ b := by unfold B; exact_mod_cast lookupBlocks_le hb1
  have hM1 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have hL1 : 1 ≤ B ^ r * 2 ^ b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB1) hM1
  have hL2 : B ^ r * 2 ^ b ≤ ((2 : ℝ) * 2 ^ b) ^ (r + 1) := by
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) hB2 r) (by linarith) (by positivity)
      (by positivity)
  have hεL : ε * (B ^ r * 2 ^ b) ≤ η :=
    (mul_le_mul_of_nonneg_left hL2 hε0).trans hε.le
  have hεη : ε ≤ η := (le_mul_of_one_le_right hε0 hL1).trans hεL
  refine ⟨hε0, hεη.trans (min_le_right _ _), fun W hW => ?_⟩
  set Y := Real.sqrt (C3 * ((W / B) ^ r / (2 : ℝ) ^ b))
  have hY2 : Y ^ 2 = C3 * ((W / B) ^ r / (2 : ℝ) ^ b) := Real.sq_sqrt (by positivity)
  have hεY2 : ε ≤ Y ^ 2 := by
    rw [hY2]
    have h1 : 1 / (B ^ r * 2 ^ b) ≤ (W / B) ^ r / 2 ^ b := by
      rw [div_pow, div_div, one_div]
      rw [div_eq_mul_inv]
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hW)
    have h2 : ε ≤ C3 * (1 / (B ^ r * 2 ^ b)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      exact hεL.trans ((min_le_left _ _).trans (min_le_right _ _))
    exact h2.trans (mul_le_mul_of_nonneg_left h1 hC3.le)
  refine ⟨?_, hεY2⟩
  have hY0 : 0 ≤ Y := Real.sqrt_nonneg _
  rcases le_or_gt 1 Y with h | h
  · exact (hεη.trans ((min_le_left _ _).trans (min_le_left _ _))).trans h
  · exact hεY2.trans (by nlinarith)

/-- **Theorem 6** (finite constant-predictor threshold). Fix a prime `p`, upper exponents
`a :: es` (layer `d-1` down to layer 3), output exponent `s + 1` and a bound `q ≥ 4` on the
second-layer gates; `r = max(1, D)`, `M = 2^b`, `B = lookupBlocks b`. There is `c > 0`
such that for all large `b`, every sign predicate `target` of the lookup sum modulo `p`,
with actual bias `ν = 𝔼 F_f`:

* at uniform advantage `δ` with `Γ = 2δ - |ν| > 0`, `W₁₂ ≥ c B (M Γ (Γ + |ν|))^(1/r)`,
  and for odd `p` even `W₁₂ ≥ c B (M Γ)^(1/r)`;
* if `target` is nonconstant, for randomized circuits with pointwise advantage `δ > 0`
  whose cost is at most `cap` on every choice of coins, `cap ≥ c B (M δ²)^(1/r)`.

The constant `c` is uniform in the predicate, the advantage and the circuit. -/
theorem theorem6 [NeZero p] (hp : p.Prime) (hq : 4 ≤ q) (a : ℕ+) (es : List ℕ+) (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in atTop, ∀ target : ZMod p → ℝ, (∀ z, |target z| = 1) →
      (∀ (V : ScheduledCircuit b p q (s + 1) (a :: es)) (δ : ℝ),
        (𝔼 w : ScheduledInput b, if target (scheduledSum w) = V.out w then (0 : ℝ) else 1)
          ≤ 1 / 2 - δ →
        0 < 2 * δ - |𝔼 w : ScheduledInput b, target (scheduledSum w)| →
        c * lookupBlocks b * ((2 : ℝ) ^ b *
            (2 * δ - |𝔼 w : ScheduledInput b, target (scheduledSum w)|) *
            ((2 * δ - |𝔼 w : ScheduledInput b, target (scheduledSum w)|) +
              |𝔼 w : ScheduledInput b, target (scheduledSum w)|)) ^
          (1 / (lookupExponent p (a :: es) s : ℝ)) ≤ V.cost ∧
        (p ≠ 2 → c * lookupBlocks b * ((2 : ℝ) ^ b *
            (2 * δ - |𝔼 w : ScheduledInput b, target (scheduledSum w)|)) ^
          (1 / (lookupExponent p (a :: es) s : ℝ)) ≤ V.cost)) ∧
      ((∃ x y, target x ≠ target y) →
        ∀ {ι : Type u} [MeasurableSpace ι] (μ : Measure ι) [IsProbabilityMeasure μ]
          (V : ι → ScheduledCircuit b p q (s + 1) (a :: es)) (cap δ : ℝ), 0 < δ →
          (∀ w, MeasurableSet {i | (V i).out w ≠ target (scheduledSum w)}) →
          (∀ w, μ.real {i | (V i).out w ≠ target (scheduledSum w)} ≤ 1 / 2 - δ) →
          (∀ i, (V i).cost ≤ cap) →
          c * lookupBlocks b * ((2 : ℝ) ^ b * δ ^ 2) ^
            (1 / (lookupExponent p (a :: es) s : ℝ)) ≤ cap) := by
  set r := lookupExponent p (a :: es) s with hrdef
  have hr : 1 ≤ r := le_max_left _ _
  set C3 := finiteConst p q s r
  have hC3 : 0 < C3 := finiteConst_pos hp (by omega) hr
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  set K : ℝ := 38 * p ^ 2 * C3
  have hK : 0 < K := by positivity
  have hK19 : 19 * C3 ≤ K := by
    have : (1 : ℝ) ≤ 2 * p ^ 2 := by nlinarith
    nlinarith
  have hK38 : 2 * p * (19 * C3) ≤ K := by
    have : (p : ℝ) ≤ p ^ 2 := by nlinarith
    nlinarith
  have hK4 : 4 * p ^ 2 * C3 ≤ K := by nlinarith
  refine ⟨(1 / K) ^ (1 / (r : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_absorb (p := p) hC3 r] with b ⟨hε0, hεp, habs⟩
  intro target htarget
  have htarget' : ∀ z, |target z| ≤ 1 := fun z => (htarget z).le
  set B : ℝ := (lookupBlocks b : ℝ)
  have hB : 0 < B := by unfold B; exact_mod_cast lookupBlocks_pos b
  set M : ℝ := (2 : ℝ) ^ b
  have hM : 0 < M := by positivity
  set ε := finiteError p b (lookupBlocks b) (lookupBlocks b / 2)
  set F : ScheduledInput b → ℝ := fun w => target (scheduledSum w)
  set ν := 𝔼 w : ScheduledInput b, F w
  have hν1 : |ν| ≤ 1 := (Finset.abs_expect_le _ _).trans
    (Finset.expect_le Finset.univ_nonempty fun w _ => (htarget _).le)
  have hbias : |ν - 𝔼 z, target z| ≤ ε := scheduled_bias target htarget'
  -- the covariance inequality with the absorbed error
  have hcov : ∀ (V : ScheduledCircuit b p q (s + 1) (a :: es)) (φ : ℝ → ℝ),
      (∀ z, 0 ≤ φ z) → (∀ z, φ z ≤ 1) → V.cost ≠ 0 →
      |𝔼 w, (F w - ν) * φ (V.out w)| ≤
        Real.sqrt (C3 * ((V.cost / B) ^ r / M)) * Real.sqrt (𝔼 w, φ (V.out w)) +
          Real.sqrt (C3 * ((V.cost / B) ^ r / M)) ∧
      0 ≤ Real.sqrt (C3 * ((V.cost / B) ^ r / M)) ∧
      ε ≤ Real.sqrt (C3 * ((V.cost / B) ^ r / M)) ∧
      ε ≤ Real.sqrt (C3 * ((V.cost / B) ^ r / M)) ^ 2 ∧
      |𝔼 w, (F w - ν) * φ (V.out w)| ≤
        Real.sqrt (C3 * ((V.cost / B) ^ r / M)) * Real.sqrt (𝔼 w, φ (V.out w)) + ε := by
    intro V φ h0 h1 hW
    have core := scheduledCore hp hq a es s V φ h0 h1 target htarget'
    obtain ⟨hY1, hY2⟩ := habs V.cost (V.one_le_cost hW)
    exact ⟨core.trans (add_le_add le_rfl hY1), Real.sqrt_nonneg _, hY1, hY2, core⟩
  have hYsq : ∀ W : ℝ, 0 ≤ W →
      Real.sqrt (C3 * ((W / B) ^ r / M)) ^ 2 = C3 * ((W / B) ^ r / M) :=
    fun W hW => Real.sq_sqrt (by positivity)
  -- converting `M Q ≤ K' (W/B)^r` into the wire bound
  have hinv : ∀ {W Q : ℝ}, 0 ≤ W → 0 ≤ Q → Q ≤ K * (W / B) ^ r →
      (1 / K) ^ (1 / (r : ℝ)) * B * Q ^ (1 / (r : ℝ)) ≤ W :=
    fun hW hQ h => invert_power hr hK hB hW hQ h
  constructor
  · intro V δ herr hΓ
    set Γ := 2 * δ - |ν|
    obtain ⟨φ, h0, h1, hadv⟩ := advantage_cov F V.out (fun w => htarget _) V.out_sign herr
    have hα0 : 0 ≤ 𝔼 w, φ (V.out w) := Finset.expect_nonneg fun _ _ => h0 _
    have hα1 : (𝔼 w, φ (V.out w)) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun _ _ => h1 _
    by_cases hW : V.cost = 0
    · exfalso
      have h := cov_of_cost V hW F φ
      rw [h, abs_zero, mul_zero, add_zero] at hadv
      nlinarith [mul_nonneg (abs_nonneg ν) hα0]
    obtain ⟨-, hY0, hY1, hY2, hc⟩ := hcov V φ h0 h1 hW
    have halg := finite_algebra hΓ (abs_nonneg ν) hν1 hα0 hα1 hε0 hY1 hY2
      (by linarith)
    rw [hYsq V.cost V.cost_nonneg] at halg
    have hmain : M * (Γ * (Γ + |ν|)) ≤ 19 * C3 * (V.cost / B) ^ r := by
      have := mul_le_mul_of_nonneg_left halg hM.le
      rw [show M * (19 * (C3 * ((V.cost / B) ^ r / M))) = 19 * C3 * (V.cost / B) ^ r by
        field_simp] at this
      exact this
    have hWB : 0 ≤ (V.cost / B) ^ r := by have := V.cost_nonneg; positivity
    have hQ0 : 0 ≤ M * Γ * (Γ + |ν|) := by have := abs_nonneg ν; positivity
    constructor
    · rw [mul_assoc M]
      exact hinv V.cost_nonneg (by rw [← mul_assoc]; exact hQ0)
        (hmain.trans (mul_le_mul_of_nonneg_right hK19 hWB))
    · intro hp2
      have hμ := odd_mean_ge hp hp2 target htarget
      have hν' : 1 / (2 * p) ≤ |ν| := by
        have h1 := abs_sub_abs_le_abs_sub (𝔼 z, target z) ν
        rw [abs_sub_comm] at h1
        have h2 : 1 / (2 * (p : ℝ)) = 1 / p - 1 / (2 * p) := by field_simp; ring
        linarith
      have hΓν : Γ / (2 * p) ≤ Γ * (Γ + |ν|) := by
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left (by linarith) hΓ.le
      have h2 : M * Γ ≤ 2 * p * (19 * C3) * (V.cost / B) ^ r := by
        have := mul_le_mul_of_nonneg_left hΓν hM.le
        have e : M * (Γ / (2 * p)) = M * Γ / (2 * p) := by ring
        rw [e, div_le_iff₀ (by positivity)] at this
        nlinarith
      exact hinv V.cost_nonneg (by positivity)
        (h2.trans (mul_le_mul_of_nonneg_right hK38 hWB))
  · intro hn ι _ μ _ V cap δ hδ hm herr hcap
    obtain ⟨i, hi⟩ := exists_coin_cov μ F (fun w => htarget _) (fun i => (V i).out)
      (fun i => (V i).out_sign) hm herr
    -- the event `out = -1`
    let φ : ℝ → ℝ := fun z => if z = 1 then 0 else 1
    have h0 : ∀ z, 0 ≤ φ z := fun z => by by_cases h : z = 1 <;> simp [φ, h]
    have h1 : ∀ z, φ z ≤ 1 := fun z => by by_cases h : z = 1 <;> simp [φ, h]
    have hsign : ∀ w, (V i).out w = 1 - 2 * φ ((V i).out w) := by
      intro w
      rcases (abs_eq zero_le_one).mp ((V i).out_sign w) with a | a <;> norm_num [φ, a]
    have hcen : (𝔼 w, (F w - ν)) = 0 := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const, sub_self]
    have hEV : (𝔼 w, (F w - ν) * (V i).out w) = -2 * 𝔼 w, (F w - ν) * φ ((V i).out w) := by
      have : ∀ w, (F w - ν) * (V i).out w = (F w - ν) - 2 * ((F w - ν) * φ ((V i).out w)) := by
        intro w
        conv_lhs => rw [hsign w]
        ring
      simp only [this, Finset.expect_sub_distrib, ← Finset.mul_expect, hcen]
      ring
    rw [hEV] at hi
    -- `1 - ν² ≥ 1/p`
    have hμ := nonconstant_mean_le target htarget hn
    have hνp : |ν| ≤ 1 - 1 / p := by
      have h1 := abs_sub_abs_le_abs_sub ν (𝔼 z, target z)
      have h2 : 1 - 2 / (p : ℝ) + 1 / (2 * p) = 1 - 1 / p - 1 / (2 * p) := by
        field_simp; ring
      have h3 : 0 < 1 / (2 * (p : ℝ)) := by positivity
      linarith
    have hgap : 1 / (p : ℝ) ≤ 1 - ν ^ 2 := by
      have : ν ^ 2 = |ν| ^ 2 := (sq_abs ν).symm
      nlinarith [abs_nonneg ν]
    have hlow : δ / p ≤ |𝔼 w, (F w - ν) * φ ((V i).out w)| := by
      have h3 : δ / p ≤ δ * (1 - ν ^ 2) := by
        rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hgap hδ.le
      have h4 := neg_abs_le (𝔼 w, (F w - ν) * φ ((V i).out w))
      linarith
    have hδp : 0 < δ / p := by positivity
    by_cases hW : (V i).cost = 0
    · rw [cov_of_cost (V i) hW F φ, abs_zero] at hlow
      linarith
    obtain ⟨-, hY0, hY1, -, hc⟩ := hcov (V i) φ h0 h1 hW
    set Y := Real.sqrt (C3 * (((V i).cost / B) ^ r / M))
    have hα1 : (𝔼 w, φ ((V i).out w)) ≤ 1 :=
      Finset.expect_le Finset.univ_nonempty fun _ _ => h1 _
    have hsα : Real.sqrt (𝔼 w, φ ((V i).out w)) ≤ 1 := Real.sqrt_le_one.mpr hα1
    have h2Y : δ / p ≤ 2 * Y := by nlinarith [mul_le_mul_of_nonneg_left hsα hY0]
    have hsq : (δ / p) ^ 2 ≤ 4 * Y ^ 2 := by nlinarith
    rw [hYsq _ (V i).cost_nonneg] at hsq
    have hcap0 : 0 ≤ cap := (V i).cost_nonneg.trans (hcap i)
    have hmono : ((V i).cost / B) ^ r ≤ (cap / B) ^ r :=
      pow_le_pow_left₀ (div_nonneg (V i).cost_nonneg hB.le)
        (div_le_div_of_nonneg_right (hcap i) hB.le) r
    have hmain : M * δ ^ 2 ≤ K * (cap / B) ^ r := by
      have e : (δ / p) ^ 2 = δ ^ 2 / p ^ 2 := div_pow δ p 2
      rw [e, div_le_iff₀ (by positivity)] at hsq
      have h5 : M * δ ^ 2 ≤ 4 * p ^ 2 * C3 * ((V i).cost / B) ^ r := by
        have := mul_le_mul_of_nonneg_left hsq hM.le
        rw [show M * (4 * (C3 * (((V i).cost / B) ^ r / M)) * p ^ 2) =
          4 * p ^ 2 * C3 * ((V i).cost / B) ^ r by field_simp] at this
        exact this
      have hWB : 0 ≤ ((V i).cost / B) ^ r := by have := (V i).cost_nonneg; positivity
      calc M * δ ^ 2 ≤ 4 * p ^ 2 * C3 * ((V i).cost / B) ^ r := h5
        _ ≤ K * ((V i).cost / B) ^ r := mul_le_mul_of_nonneg_right hK4 hWB
        _ ≤ K * (cap / B) ^ r := mul_le_mul_of_nonneg_left hmono hK.le
    exact hinv hcap0 (by positivity) hmain

/-- The quantitative remark after Theorem 1: with `η = 2δ - |μ| > 0` (`μ` the residue
average of the predicate), the uniform-input lower bound is `Ω(B (η² M)^(1/r))` as soon as
`η √M ≥ 1`; in particular whenever `η √M → ∞`. -/
theorem eta_lower_bound [NeZero p] (hp : p.Prime) (hq : 4 ≤ q) (a : ℕ+) (es : List ℕ+) (s : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ b in atTop, ∀ target : ZMod p → ℝ, (∀ z, |target z| = 1) →
      ∀ (V : ScheduledCircuit b p q (s + 1) (a :: es)) (δ : ℝ),
        (𝔼 w : ScheduledInput b, if target (scheduledSum w) = V.out w then (0 : ℝ) else 1)
          ≤ 1 / 2 - δ →
        1 ≤ (2 * δ - |𝔼 z, target z|) * Real.sqrt ((2 : ℝ) ^ b) →
        c * lookupBlocks b * ((2 : ℝ) ^ b * (2 * δ - |𝔼 z, target z|) ^ 2) ^
          (1 / (lookupExponent p (a :: es) s : ℝ)) ≤ V.cost := by
  obtain ⟨c, hc, h6⟩ := theorem6.{0} (q := q) hp hq a es s
  set r := lookupExponent p (a :: es) s
  refine ⟨c * (1 / 4) ^ (1 / (r : ℝ)), by positivity, ?_⟩
  filter_upwards [h6, (finiteError_small p 1).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with b h6b hεb
  intro target htarget V δ herr hη
  set M : ℝ := (2 : ℝ) ^ b
  have hM1 : 1 ≤ M := one_le_pow₀ one_le_two
  set μ := 𝔼 z, target z
  set ν := 𝔼 w : ScheduledInput b, target (scheduledSum w)
  set η := 2 * δ - |μ|
  set ε := finiteError p b (lookupBlocks b) (lookupBlocks b / 2)
  have hsM : 0 < Real.sqrt M := Real.sqrt_pos.mpr (by positivity)
  have hsM' : Real.sqrt M ≤ M := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hη0 : 0 < η := by
    by_contra h
    push Not at h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h hsM.le]
  have hηM : 1 / M ≤ η := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hε : ε ≤ η / 2 := by
    rw [pow_one] at hεb
    have h1 : ε * 2 * M ≤ 1 / 2 := by linarith
    have h2 : ε ≤ 1 / (4 * M) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h3 : 1 / (4 * M) ≤ 1 / (2 * M) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have h4 : 1 / (2 * M) = (1 / M) / 2 := by field_simp
    linarith
  have hbias := scheduled_bias (p := p) (b := b) target (fun z => (htarget z).le)
  have hν : |ν| ≤ |μ| + ε := by
    have := abs_sub_abs_le_abs_sub ν μ
    linarith
  have hΓ : η / 2 ≤ 2 * δ - |ν| := by linarith
  have hΓ0 : 0 < 2 * δ - |ν| := by linarith
  have hmain := ((h6b target htarget).1 V δ herr hΓ0).1
  have hle : M * η ^ 2 / 4 ≤ M * (2 * δ - |ν|) * (2 * δ - |ν| + |ν|) := by
    have h1 : (η / 2) ^ 2 ≤ (2 * δ - |ν|) * (2 * δ - |ν| + |ν|) := by
      nlinarith [abs_nonneg ν]
    nlinarith
  have hroot := Real.rpow_le_rpow (by positivity) hle (by positivity : 0 ≤ 1 / (r : ℝ))
  rw [show M * η ^ 2 / 4 = 1 / 4 * (M * η ^ 2) by ring,
    Real.mul_rpow (by norm_num) (by positivity)] at hroot
  have hB : (0 : ℝ) ≤ lookupBlocks b := Nat.cast_nonneg _
  calc c * (1 / 4) ^ (1 / (r : ℝ)) * lookupBlocks b * (M * η ^ 2) ^ (1 / (r : ℝ))
      = c * lookupBlocks b * ((1 / 4) ^ (1 / (r : ℝ)) * (M * η ^ 2) ^ (1 / (r : ℝ))) := by ring
    _ ≤ c * lookupBlocks b * (M * (2 * δ - |ν|) * (2 * δ - |ν| + |ν|)) ^ (1 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
    _ ≤ V.cost := hmain

end

end PrimeLookup
