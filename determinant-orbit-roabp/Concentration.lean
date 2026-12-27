module

public import Mathlib

@[expose] public section

/-!
# Concentration tools

Hoeffding's lemma for a centred Bernoulli variable, and Hoeffding-type tail bounds for
`|T ∩ P|` when `T` is a uniform subset of `G` (`card_powerset_dev_le`) or a uniform subset of `G`
of fixed size (hypergeometric case, `card_powersetCard_dev_le`), stated as counting bounds.
-/

namespace DetOrbit

open Finset Real MeasureTheory ProbabilityTheory

/-- **Hoeffding's lemma** for a centred Bernoulli variable: for `0 ≤ p ≤ 1` and real `u`,
`p e^{u(1-p)} + (1-p) e^{-up} ≤ e^{u²/8}`. -/
theorem hoeffding_scalar {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : ℝ) :
    p * exp (u * (1 - p)) + (1 - p) * exp (-u * p) ≤ exp (u ^ 2 / 8) := by
  have hq0 : 0 ≤ 1 - p := by linarith
  set μ : Measure Bool := ENNReal.ofReal p • Measure.dirac true +
    ENNReal.ofReal (1 - p) • Measure.dirac false with hμ
  have hint : ∀ f : Bool → ℝ, ∫ b, f b ∂μ = p * f true + (1 - p) * f false := by
    intro f
    have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    have h2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
      (integrable_dirac (by simp)).smul_measure (by simp)
    rw [hμ, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac]
    simp [ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal hq0]
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [hμ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hp0 hq0]
    simp
  set X : Bool → ℝ := fun b => if b then 1 - p else -p with hX
  have hsub : HasSubgaussianMGF X ((‖(1 - p) - (-p)‖₊ / 2) ^ 2) μ := by
    refine hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
      (Measurable.aemeasurable (measurable_of_finite _)) (ae_of_all _ ?_) ?_
    · intro b
      cases b <;> simp [X]
    · rw [hint]; simp [X]; ring
  have h := hsub.mgf_le u
  rw [mgf, hint] at h
  have hn : (‖(1 - p) - (-p)‖₊ : ℝ) = 1 := by simp
  simp only [X, ite_true, Bool.false_eq_true, ite_false] at h
  calc p * exp (u * (1 - p)) + (1 - p) * exp (-u * p)
      = p * exp (u * (1 - p)) + (1 - p) * exp (u * -p) := by ring_nf
    _ ≤ _ := h
    _ = exp (u ^ 2 / 8) := by
        congr 1
        push_cast [hn]
        ring

/-- Exponential Markov inequality for counting: for `s ≥ 0`,
`#{x ∈ S | z ≤ X x} · e^{sz} ≤ ∑_{x ∈ S} e^{s X x}`. -/
theorem card_filter_mul_exp_le {β : Type*} (S : Finset β) (X : β → ℝ) {s : ℝ} (hs : 0 ≤ s)
    (z : ℝ) [DecidablePred fun x => z ≤ X x] :
    ((S.filter fun x => z ≤ X x).card : ℝ) * exp (s * z) ≤ ∑ x ∈ S, exp (s * X x) := by
  calc ((S.filter fun x => z ≤ X x).card : ℝ) * exp (s * z)
      = ∑ x ∈ S.filter (fun x => z ≤ X x), exp (s * z) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ S.filter (fun x => z ≤ X x), exp (s * X x) := by
        refine sum_le_sum fun x hx => ?_
        rw [mem_filter] at hx
        exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.2 hs)
    _ ≤ ∑ x ∈ S, exp (s * X x) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (exp_pos _).le

variable {α : Type*} [DecidableEq α]

/-- The moment generating function of `|T ∩ P|` for a uniform subset `T` of `G`, unnormalised:
`∑_{T ⊆ G} e^{s |T ∩ P|} = 2^{|G| - |P|} (1 + e^s)^{|P|}`. -/
theorem sum_powerset_exp_card_inter (G P : Finset α) (hP : P ⊆ G) (s : ℝ) :
    ∑ T ∈ G.powerset, exp (s * (T ∩ P).card) =
      2 ^ (G.card - P.card) * (1 + exp s) ^ P.card := by
  set w : α → ℝ := fun x => if x ∈ P then exp s else 1 with hw
  have h1 : ∀ T : Finset α, exp (s * (T ∩ P).card) = ∏ x ∈ T, w x := by
    intro T
    rw [hw, prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, mul_comm,
      ← exp_nat_mul]
  rw [sum_congr rfl fun T _ => h1 T, ← prod_one_add, hw]
  have h2 : ∀ x ∈ G, (1 + if x ∈ P then exp s else 1) = if x ∈ P then 1 + exp s else 2 := by
    intro x _; split_ifs <;> norm_num
  rw [prod_congr rfl h2, prod_ite, prod_const, prod_const, filter_mem_eq_inter,
    inter_eq_right.mpr hP, mul_comm]
  congr 2
  rw [filter_notMem_eq_sdiff, card_sdiff_of_subset hP]

/-- Sub-Gaussian bound for a uniform subset:
`∑_{T ⊆ G} e^{s (|T ∩ P| - |P|/2)} ≤ 2^{|G|} e^{|P| s² / 8}`. -/
theorem sum_powerset_exp_dev_le (G P : Finset α) (hP : P ⊆ G) (s : ℝ) :
    ∑ T ∈ G.powerset, exp (s * (((T ∩ P).card : ℝ) - P.card / 2)) ≤
      2 ^ G.card * exp (P.card * s ^ 2 / 8) := by
  have hl : P.card ≤ G.card := card_le_card hP
  have e1 : ∀ T : Finset α, exp (s * (((T ∩ P).card : ℝ) - P.card / 2)) =
      exp (s * (T ∩ P).card) * exp (-s / 2) ^ P.card := by
    intro T
    rw [← exp_nat_mul, ← exp_add]; congr 1; ring
  rw [sum_congr rfl fun T _ => e1 T, ← sum_mul, sum_powerset_exp_card_inter G P hP, mul_assoc,
    ← mul_pow]
  have e2 : (1 + exp s) * exp (-s / 2) = 2 * cosh (s / 2) := by
    rw [cosh_eq, add_mul, one_mul, ← exp_add]
    ring_nf
  have e3 : (2 : ℝ) ^ G.card = 2 ^ (G.card - P.card) * 2 ^ P.card := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  rw [e2, mul_pow, e3, mul_assoc]
  gcongr
  calc cosh (s / 2) ^ P.card ≤ exp ((s / 2) ^ 2 / 2) ^ P.card :=
        pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) _
    _ = exp (P.card * s ^ 2 / 8) := by
        rw [← exp_nat_mul]; congr 1; ring

/-- **Tail bound for uniform subsets.**  For `P ⊆ G` with `|P| = l > 0` and `z > 0`, the number
of subsets `T ⊆ G` with `| |T ∩ P| - l/2 | ≥ z` is at most `2 · 2^{|G|} e^{-2 z² / l}`. -/
theorem card_powerset_dev_le (G P : Finset α) (hP : P ⊆ G) (l : ℕ) (hl : P.card = l)
    (hl0 : 0 < l) {z : ℝ} (hz : 0 < z) :
    ((G.powerset.filter fun T => z ≤ |((T ∩ P).card : ℝ) - l / 2|).card : ℝ) ≤
      2 * 2 ^ G.card * exp (-2 * z ^ 2 / l) := by
  classical
  subst hl
  have hlpos : (0 : ℝ) < P.card := by exact_mod_cast hl0
  set X : Finset α → ℝ := fun T => ((T ∩ P).card : ℝ) - P.card / 2 with hX
  set s : ℝ := 4 * z / P.card with hs
  have hs0 : 0 ≤ s := by positivity
  have one : ∀ ε : ℝ, ε ^ 2 = 1 →
      ((G.powerset.filter fun T => z ≤ ε * X T).card : ℝ) ≤
        2 ^ G.card * exp (-2 * z ^ 2 / P.card) := by
    intro ε hε
    have hm := card_filter_mul_exp_le G.powerset (fun T => ε * X T) hs0 z
    have hsum : ∑ T ∈ G.powerset, exp (s * (ε * X T)) ≤ 2 ^ G.card * exp (P.card * s ^ 2 / 8) := by
      have := sum_powerset_exp_dev_le G P hP (s * ε)
      rw [mul_pow, hε, mul_one] at this
      simpa only [hX, mul_assoc] using this
    have h3 : exp (P.card * s ^ 2 / 8) = exp (-2 * z ^ 2 / P.card) * exp (s * z) := by
      rw [← exp_add]; congr 1; rw [hs]; field_simp; ring
    rw [h3, ← mul_assoc] at hsum
    exact le_of_mul_le_mul_right (hm.trans hsum) (exp_pos _)
  have hsub : (G.powerset.filter fun T => z ≤ |X T|) ⊆
      (G.powerset.filter fun T => z ≤ 1 * X T) ∪ (G.powerset.filter fun T => z ≤ (-1) * X T) := by
    intro T hT
    rw [mem_filter] at hT
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.mp hT.2 with h | h
    · right; exact ⟨hT.1, by linarith⟩
    · left; exact ⟨hT.1, by linarith⟩
  calc ((G.powerset.filter fun T => z ≤ |X T|).card : ℝ)
      ≤ ((G.powerset.filter fun T => z ≤ 1 * X T).card : ℝ) +
          (G.powerset.filter fun T => z ≤ (-1) * X T).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ 2 ^ G.card * exp (-2 * z ^ 2 / P.card) + 2 ^ G.card * exp (-2 * z ^ 2 / P.card) :=
        add_le_add (one 1 (by norm_num)) (one (-1) (by norm_num))
    _ = 2 * 2 ^ G.card * exp (-2 * z ^ 2 / P.card) := by ring

/-- The number of `c`-subsets of `G` containing a given `A ⊆ G` with `|A| ≤ c`. -/
theorem card_powersetCard_superset (G A : Finset α) (hA : A ⊆ G) (c : ℕ) (hac : A.card ≤ c) :
    ((G.powersetCard c).filter fun T => A ⊆ T).card = (G.card - A.card).choose (c - A.card) := by
  rw [← card_sdiff_of_subset hA, ← card_powersetCard]
  refine card_nbij' (fun T => T \ A) (fun U => U ∪ A) ?_ ?_ ?_ ?_
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT
    simp only [mem_coe, mem_powersetCard]
    refine ⟨sdiff_subset_sdiff hT.1.1 le_rfl, ?_⟩
    rw [card_sdiff_of_subset hT.2, hT.1.2]
  · intro U hU
    simp only [mem_coe, mem_powersetCard] at hU
    simp only [mem_coe, mem_filter, mem_powersetCard]
    have hd : Disjoint U A := by
      have := hU.1
      rw [subset_sdiff] at this
      exact this.2
    refine ⟨⟨union_subset (hU.1.trans sdiff_subset) hA, ?_⟩, subset_union_right⟩
    rw [card_union_of_disjoint hd, hU.2]
    omega
  · intro T hT
    simp only [mem_coe, mem_filter, mem_powersetCard] at hT
    exact sdiff_union_of_subset hT.2
  · intro U hU
    simp only [mem_coe, mem_powersetCard] at hU
    have hd : Disjoint U A := by
      have := hU.1
      rw [subset_sdiff] at this
      exact this.2
    exact union_sdiff_cancel_right hd

/-- `binom(m-a, c-a) ≤ binom(m, c) (c/m)^a` for `a ≤ c ≤ m`, `0 < m`. -/
theorem choose_sub_le (m c : ℕ) (hc : c ≤ m) (hm : 0 < m) :
    ∀ a : ℕ, a ≤ c → ((m - a).choose (c - a) : ℝ) ≤ m.choose c * ((c : ℝ) / m) ^ a := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  intro a
  induction a with
  | zero => intro _; simp
  | succ a ih =>
    intro ha
    have ih := ih (by omega)
    obtain ⟨n, hn⟩ : ∃ n, m - a = n + 1 := ⟨m - a - 1, by omega⟩
    obtain ⟨k, hk⟩ : ∃ k, c - a = k + 1 := ⟨c - a - 1, by omega⟩
    have e1 : m - (a + 1) = n := by omega
    have e2 : c - (a + 1) = k := by omega
    rw [e1, e2]
    rw [hn, hk] at ih
    have h := Nat.add_one_mul_choose_eq n k
    have hR : ((n : ℝ) + 1) * n.choose k = (n + 1).choose (k + 1) * (k + 1) := by
      exact_mod_cast h
    have hnk : ((k : ℝ) + 1) * m ≤ c * (n + 1) := by
      have : k + 1 + a = c := by omega
      have : n + 1 + a = m := by omega
      have : (k + 1) * m ≤ c * (n + 1) := by nlinarith
      exact_mod_cast this
    have hn0 : (0 : ℝ) < n + 1 := by positivity
    have hcm : (0 : ℝ) ≤ (c : ℝ) / m := by positivity
    have hC : (0 : ℝ) ≤ (n + 1).choose (k + 1) := by positivity
    rw [pow_succ, ← mul_assoc]
    have h3 : (n.choose k : ℝ) = (n + 1).choose (k + 1) * ((k + 1) / (n + 1)) := by
      field_simp; linarith
    rw [h3]
    have h4 : ((k : ℝ) + 1) / (n + 1) ≤ c / m := by
      rw [div_le_div_iff₀ hn0 hmR]; linarith
    calc ((n + 1).choose (k + 1) : ℝ) * ((k + 1) / (n + 1))
        ≤ (n + 1).choose (k + 1) * (c / m) := mul_le_mul_of_nonneg_left h4 hC
      _ ≤ m.choose c * (c / m) ^ a * (c / m) := mul_le_mul_of_nonneg_right ih hcm

/-- A fixed `A ⊆ G` lies in at most a `(c/m)^{|A|}` fraction of the `c`-subsets of `G`. -/
theorem card_superset_le (G A : Finset α) (hA : A ⊆ G) (c : ℕ) (hc : c ≤ G.card)
    (hm : 0 < G.card) :
    (((G.powersetCard c).filter fun T => A ⊆ T).card : ℝ) ≤
      G.card.choose c * ((c : ℝ) / G.card) ^ A.card := by
  by_cases hac : A.card ≤ c
  · rw [card_powersetCard_superset G A hA c hac]
    exact choose_sub_le _ _ hc hm _ hac
  · have : ((G.powersetCard c).filter fun T => A ⊆ T) = ∅ := by
      rw [filter_eq_empty_iff]
      intro T hT hAT
      rw [mem_powersetCard] at hT
      exact hac (hT.2 ▸ card_le_card hAT)
    rw [this, card_empty, Nat.cast_zero]
    positivity

/-- Moment bound for `|T ∩ P|`, `T` a uniform `c`-subset of `G` (`m = |G|`, `p = c/m`): for
`y ≥ 1`, `∑_T y^{|T ∩ P|} ≤ binom(m,c) (1 - p + p y)^{|P|}`. -/
theorem sum_powersetCard_pow_le (G P : Finset α) (hP : P ⊆ G) (c : ℕ) (hc : c ≤ G.card)
    (hm : 0 < G.card) {y : ℝ} (hy : 1 ≤ y) :
    ∑ T ∈ G.powersetCard c, y ^ (T ∩ P).card ≤
      G.card.choose c * (1 - (c : ℝ) / G.card + (c : ℝ) / G.card * y) ^ P.card := by
  set p : ℝ := (c : ℝ) / G.card with hp
  have e1 : ∀ T : Finset α, y ^ (T ∩ P).card = ∑ A ∈ (T ∩ P).powerset, (y - 1) ^ A.card := by
    intro T
    have := sum_pow_mul_eq_add_pow (y - 1) (1 : ℝ) (T ∩ P)
    simp only [one_pow, mul_one, sub_add_cancel] at this
    exact this.symm
  rw [sum_congr rfl fun T _ => e1 T]
  rw [sum_comm' (t' := P.powerset) (s' := fun A => (G.powersetCard c).filter fun T => A ⊆ T)]
  swap
  · intro T A
    simp only [mem_powerset, mem_filter, subset_inter_iff]
    tauto
  simp only [sum_const, nsmul_eq_mul]
  calc ∑ A ∈ P.powerset, (((G.powersetCard c).filter fun T => A ⊆ T).card : ℝ) * (y - 1) ^ A.card
      ≤ ∑ A ∈ P.powerset, (G.card.choose c * p ^ A.card) * (y - 1) ^ A.card := by
        refine sum_le_sum fun A hA => ?_
        exact mul_le_mul_of_nonneg_right
          (card_superset_le G A ((mem_powerset.mp hA).trans hP) c hc hm)
          (pow_nonneg (by linarith) _)
    _ = G.card.choose c * ∑ A ∈ P.powerset, ((y - 1) * p) ^ A.card * 1 ^ (P.card - A.card) := by
        rw [mul_sum]
        refine sum_congr rfl fun A _ => ?_
        rw [one_pow, mul_one, mul_pow]; ring
    _ = G.card.choose c * (1 - p + p * y) ^ P.card := by
        rw [sum_pow_mul_eq_add_pow]; congr 2; ring

/-- Upper tail for fixed-size subsets. -/
theorem card_powersetCard_upper_le (G P : Finset α) (hP : P ⊆ G) (c : ℕ) (hc : c ≤ G.card)
    (hm : 0 < G.card) (hl : 0 < P.card) {z : ℝ} (hz : 0 < z) :
    (((G.powersetCard c).filter fun T =>
        z ≤ ((T ∩ P).card : ℝ) - (c : ℝ) / G.card * P.card).card : ℝ) ≤
      G.card.choose c * exp (-2 * z ^ 2 / P.card) := by
  classical
  set p : ℝ := (c : ℝ) / G.card with hp
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by exact_mod_cast hm)]; exact_mod_cast hc
  have hlR : (0 : ℝ) < P.card := by exact_mod_cast hl
  set s : ℝ := 4 * z / P.card with hs
  have hs0 : 0 ≤ s := by positivity
  have hmk := card_filter_mul_exp_le (G.powersetCard c)
    (fun T => ((T ∩ P).card : ℝ) - p * P.card) hs0 z
  have hsum : ∑ T ∈ G.powersetCard c, exp (s * (((T ∩ P).card : ℝ) - p * P.card)) ≤
      G.card.choose c * exp (P.card * s ^ 2 / 8) := by
    have e : ∀ T : Finset α, exp (s * (((T ∩ P).card : ℝ) - p * P.card)) =
        exp s ^ (T ∩ P).card * exp (-s * p) ^ P.card := by
      intro T; rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]; congr 1; ring
    rw [sum_congr rfl fun T _ => e T, ← sum_mul]
    have h1 := sum_powersetCard_pow_le G P hP c hc hm (y := exp s) (one_le_exp hs0)
    rw [← hp] at h1
    calc (∑ T ∈ G.powersetCard c, exp s ^ (T ∩ P).card) * exp (-s * p) ^ P.card
        ≤ G.card.choose c * (1 - p + p * exp s) ^ P.card * exp (-s * p) ^ P.card :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = G.card.choose c * (p * exp (s * (1 - p)) + (1 - p) * exp (-s * p)) ^ P.card := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          rw [show s * (1 - p) = s + -s * p by ring, exp_add]; ring
      _ ≤ G.card.choose c * exp (s ^ 2 / 8) ^ P.card := by
          have h0 : 0 ≤ 1 - p := by linarith
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (hoeffding_scalar hp0 hp1 s) _) (by positivity)
      _ = G.card.choose c * exp (P.card * s ^ 2 / 8) := by
          rw [← exp_nat_mul]; congr 2; ring
  have h3 : exp (P.card * s ^ 2 / 8) = exp (-2 * z ^ 2 / P.card) * exp (s * z) := by
    rw [← exp_add]; congr 1; rw [hs]; field_simp; ring
  rw [h3, ← mul_assoc] at hsum
  exact le_of_mul_le_mul_right (hmk.trans hsum) (exp_pos _)

/-- **Tail bound for fixed-size subsets (hypergeometric Hoeffding bound).**  Let `|G| = m > 0`,
`c ≤ m`, `p = c/m`, `P ⊆ G` with `|P| = l > 0`, and `z > 0`.  The number of `c`-subsets `T` of
`G` with `| |T ∩ P| - p l | ≥ z` is at most `2 binom(m, c) e^{-2 z² / l}`. -/
theorem card_powersetCard_dev_le (G P : Finset α) (m c l : ℕ) (hG : G.card = m) (hc : c ≤ m)
    (hm : 0 < m) (hP : P ⊆ G) (hl : P.card = l) (hl0 : 0 < l) {z : ℝ} (hz : 0 < z) :
    (((G.powersetCard c).filter fun T =>
        z ≤ |((T ∩ P).card : ℝ) - (c : ℝ) / m * l|).card : ℝ) ≤
      2 * (m.choose c) * exp (-2 * z ^ 2 / l) := by
  classical
  subst hG hl
  have hmR : (0 : ℝ) < G.card := by exact_mod_cast hm
  -- lower tail via complements
  have hlow : (((G.powersetCard c).filter fun T =>
      z ≤ -(((T ∩ P).card : ℝ) - (c : ℝ) / G.card * P.card)).card : ℝ) ≤
      G.card.choose c * exp (-2 * z ^ 2 / P.card) := by
    have hup := card_powersetCard_upper_le G P hP (G.card - c) (Nat.sub_le _ _) hm hl0 hz
    rw [Nat.choose_symm hc] at hup
    refine le_trans ?_ hup
    exact_mod_cast card_le_card_of_injOn (fun T => G \ T)
      (by
        intro T hT
        simp only [mem_coe, mem_filter, mem_powersetCard] at hT ⊢
        refine ⟨⟨sdiff_subset, by rw [card_sdiff_of_subset hT.1.1, hT.1.2]⟩, ?_⟩
        have e1 : (G \ T) ∩ P = P \ (T ∩ P) := by
          ext x; simp only [mem_inter, mem_sdiff]
          constructor
          · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, fun h => h1 h.1⟩
          · rintro ⟨h2, h1⟩; exact ⟨⟨hP h2, fun h => h1 ⟨h, h2⟩⟩, h2⟩
        rw [e1, card_sdiff_of_subset inter_subset_right, Nat.cast_sub (card_le_card inter_subset_right),
          Nat.cast_sub hc]
        have := hT.2
        field_simp at this ⊢
        linarith)
      (by
        intro T hT U hU h
        simp only [mem_coe, mem_filter, mem_powersetCard] at hT hU
        have := congrArg (fun V => G \ V) h
        simp only at this
        rwa [Finset.sdiff_sdiff_eq_self hT.1.1, Finset.sdiff_sdiff_eq_self hU.1.1] at this)
  have hupp := card_powersetCard_upper_le G P hP c hc hm hl0 hz
  have hsub : ((G.powersetCard c).filter fun T =>
        z ≤ |((T ∩ P).card : ℝ) - (c : ℝ) / G.card * P.card|) ⊆
      ((G.powersetCard c).filter fun T => z ≤ ((T ∩ P).card : ℝ) - (c : ℝ) / G.card * P.card) ∪
      ((G.powersetCard c).filter fun T =>
        z ≤ -(((T ∩ P).card : ℝ) - (c : ℝ) / G.card * P.card)) := by
    intro T hT
    rw [mem_filter] at hT
    rw [mem_union, mem_filter, mem_filter]
    rcases le_abs'.mp hT.2 with h | h
    · right; exact ⟨hT.1, by linarith⟩
    · left; exact ⟨hT.1, h⟩
  calc _ ≤ (((G.powersetCard c).filter fun T =>
          z ≤ ((T ∩ P).card : ℝ) - (c : ℝ) / G.card * P.card).card : ℝ) +
        ((G.powersetCard c).filter fun T =>
          z ≤ -(((T ∩ P).card : ℝ) - (c : ℝ) / G.card * P.card)).card := by
        exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    _ ≤ _ := add_le_add hupp hlow
    _ = _ := by ring

end DetOrbit
