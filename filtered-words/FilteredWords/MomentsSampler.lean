module

public import FilteredWords.Moments

@[expose] public section

/-! # Note §5: the single-list sampler and the pooled leave-one-out sampler

Item 5: a single list, sampled proportionally to its masses, selects an accepted word `x` with
probability `q x = Ex (X_x / Zhat) ≥ w x / (C Z)`; hence total variation at most `1 - 1/C ≤ s/K`.

Item 6: pooling `t` independent lists gives the two-sided bounds
`t p / (t - 1 + C) ≤ Ex (Y/S) ≤ t p / ((1-b)(t-1)) + t exp (-(t-1) b^2/6)`. -/

namespace FilteredWords

open Finset

/-- Cauchy–Schwarz applied to `X/S` and `X*S` when `0 ≤ X ≤ S`: `(Ex X)^2 ≤ Ex (X/S) * Ex (X*S)`. -/
lemma Ex_sq_le_ratio_mul {Ω : Type*} [Fintype Ω] (Xf Sf : Ω → ℝ) (hX : ∀ ω, 0 ≤ Xf ω)
    (hle : ∀ ω, Xf ω ≤ Sf ω) :
    Ex Xf ^ 2 ≤ Ex (fun ω => Xf ω / Sf ω) * Ex (fun ω => Xf ω * Sf ω) := by
  have hS : ∀ ω, 0 ≤ Sf ω := fun ω => (hX ω).trans (hle ω)
  have h := Ex_mul_sq_le (fun ω => Real.sqrt (Xf ω / Sf ω)) (fun ω => Real.sqrt (Xf ω * Sf ω))
  have e1 : ∀ ω, Real.sqrt (Xf ω / Sf ω) * Real.sqrt (Xf ω * Sf ω) = Xf ω := by
    intro ω
    rw [← Real.sqrt_mul (div_nonneg (hX ω) (hS ω))]
    rcases (hS ω).lt_or_eq with hpos | hzero
    · rw [show Xf ω / Sf ω * (Xf ω * Sf ω) = Xf ω * Xf ω by field_simp]
      exact Real.sqrt_mul_self (hX ω)
    · have hx0 : Xf ω = 0 := le_antisymm (hzero ▸ hle ω) (hX ω)
      simp [hx0]
  have e2 : ∀ ω, Real.sqrt (Xf ω / Sf ω) ^ 2 = Xf ω / Sf ω :=
    fun ω => Real.sq_sqrt (div_nonneg (hX ω) (hS ω))
  have e3 : ∀ ω, Real.sqrt (Xf ω * Sf ω) ^ 2 = Xf ω * Sf ω :=
    fun ω => Real.sq_sqrt (mul_nonneg (hX ω) (hS ω))
  rw [Ex_congr e1, Ex_congr e2, Ex_congr e3] at h
  exact h

/-- Bernoulli: `1 - 1/(1+1/K)^s ≤ s/K`. (Item 5(d).) -/
theorem one_sub_inv_pow_le (s : ℕ) {K : ℝ} (hK : 0 < K) : 1 - 1 / (1 + 1 / K) ^ s ≤ s / K := by
  have hK1 : 0 < K + 1 := by linarith
  have hb : 1 + (s : ℝ) * (-(1 / (K + 1))) ≤ (1 + -(1 / (K + 1))) ^ s :=
    one_add_mul_le_pow (by
      have : 1 / (K + 1) ≤ 1 := by rw [div_le_one hK1]; linarith
      linarith) s
  have e : 1 + -(1 / (K + 1)) = 1 / (1 + 1 / K) := by field_simp; ring
  rw [e, one_div_pow] at hb
  have h2 : (s : ℝ) / (K + 1) ≤ s / K :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hK (by linarith)
  have e2 : (s : ℝ) * (-(1 / (K + 1))) = -((s : ℝ) / (K + 1)) := by ring
  rw [e2] at hb
  linarith

namespace MomentEstimator

variable {Ω α : Type*} [Fintype Ω] (E : MomentEstimator Ω α)

/-! ## Item 5: the single-list sampler -/

/-- Marginal probability that sampling one list proportionally to its masses returns `x`. -/
noncomputable def q (x : α) : ℝ := Ex (fun ω => E.X x ω / E.Zhat ω)

lemma q_nonneg {x : α} (hx : x ∈ E.acc) : 0 ≤ E.q x :=
  Ex_nonneg fun ω => div_nonneg (E.X_nonneg x hx ω) (E.Zhat_nonneg ω)

/-- **Item 5(a).** `q x ≥ w x / (C Z)` (Cauchy on `X/Zhat` and `X*Zhat`). -/
theorem q_lower [Nonempty Ω] (hZ : 0 < E.Z) {x : α} (hx : x ∈ E.acc) :
    E.w x / (E.C * E.Z) ≤ E.q x := by
  have hC := E.one_le_C hZ
  have hcs := Ex_sq_le_ratio_mul (E.X x) E.Zhat (E.X_nonneg x hx) (E.X_le_Zhat hx)
  rw [E.mean x hx] at hcs
  have hq := E.q_nonneg hx
  have hmix := E.mix' hx
  have h1 : E.w x ^ 2 ≤ E.q x * (E.C * E.w x * E.Z) :=
    hcs.trans (mul_le_mul_of_nonneg_left hmix hq)
  rcases (E.w_nonneg x hx).lt_or_eq with hw | hw
  · rw [div_le_iff₀ (by positivity)]
    have : E.w x * E.w x ≤ E.w x * (E.q x * (E.C * E.Z)) := by nlinarith
    nlinarith [le_of_mul_le_mul_left this hw]
  · rw [← hw, zero_div]; exact hq

/-- **Item 5(b).** The marginals sum to at most one. -/
theorem sum_q_le_one [Nonempty Ω] : ∑ x ∈ E.acc, E.q x ≤ 1 := by
  unfold q
  rw [← Ex_sum]
  calc Ex (fun ω => ∑ x ∈ E.acc, E.X x ω / E.Zhat ω) ≤ Ex (fun _ : Ω => (1 : ℝ)) := by
        refine Ex_mono fun ω => ?_
        rw [← sum_div]
        exact div_le_one_of_le₀ le_rfl (E.Zhat_nonneg ω)
    _ = 1 := Ex_const 1

/-- **Item 5(c).** Total variation from the target distribution `w/Z` is at most `1 - 1/C`. -/
theorem tv_le [Nonempty Ω] (hZ : 0 < E.Z) :
    ∑ x ∈ E.acc, max 0 (E.w x / E.Z - E.q x) ≤ 1 - 1 / E.C := by
  have hC := E.one_le_C hZ
  have hC0 : 0 < E.C := by linarith
  have hfac : 0 ≤ 1 - 1 / E.C := by
    rw [sub_nonneg, div_le_one hC0]; exact hC
  calc ∑ x ∈ E.acc, max 0 (E.w x / E.Z - E.q x) ≤ ∑ x ∈ E.acc, E.w x / E.Z * (1 - 1 / E.C) := by
        refine sum_le_sum fun x hx => max_le ?_ ?_
        · exact mul_nonneg (div_nonneg (E.w_nonneg x hx) hZ.le) hfac
        · have := E.q_lower hZ hx
          have e : E.w x / E.Z * (1 - 1 / E.C) = E.w x / E.Z - E.w x / (E.C * E.Z) := by
            field_simp
          rw [e]; linarith
    _ = 1 - 1 / E.C := by
        rw [← sum_mul, ← sum_div]
        have : (∑ x ∈ E.acc, E.w x) / E.Z = 1 := div_self hZ.ne'
        rw [this, one_mul]

/-- **Item 5(c)+(d).** For `C = (1+1/K)^s` the total variation is at most `s/K`. -/
theorem tv_le_s_div_K [Nonempty Ω] (hZ : 0 < E.Z) (s : ℕ) {K : ℝ} (hK : 0 < K)
    (hCK : E.C = (1 + 1 / K) ^ s) :
    ∑ x ∈ E.acc, max 0 (E.w x / E.Z - E.q x) ≤ s / K := by
  have := one_sub_inv_pow_le s hK
  rw [← hCK] at this
  exact (E.tv_le hZ).trans this

/-! ## Item 6: the pooled sampler -/

/-- Total mass `S` of `t` pooled lists. -/
def poolS {t : ℕ} (ω : Fin t → Ω) : ℝ := ∑ i, E.Zhat (ω i)

/-- Pooled mass `Y` of the word `x` in `t` pooled lists. -/
def poolY {t : ℕ} (x : α) (ω : Fin t → Ω) : ℝ := ∑ i, E.X x (ω i)

lemma poolY_nonneg {t : ℕ} {x : α} (hx : x ∈ E.acc) (ω : Fin t → Ω) : 0 ≤ E.poolY x ω :=
  sum_nonneg fun i _ => E.X_nonneg x hx (ω i)

lemma poolY_le_poolS {t : ℕ} {x : α} (hx : x ∈ E.acc) (ω : Fin t → Ω) :
    E.poolY x ω ≤ E.poolS ω :=
  sum_le_sum fun i _ => E.X_le_Zhat hx (ω i)

lemma Ex_poolY [Nonempty Ω] {t : ℕ} {x : α} (hx : x ∈ E.acc) :
    Ex (fun ω : Fin t → Ω => E.poolY x ω) = t * E.w x := by
  unfold poolY
  rw [Ex_sum]
  simp only [Ex_pi_single, E.mean x hx, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- By independence and (1): `Ex (Y S) ≤ t (t - 1 + C) w x Z`. -/
lemma Ex_poolY_mul_poolS [Nonempty Ω] {t : ℕ} (ht : 1 ≤ t) {x : α} (hx : x ∈ E.acc) :
    Ex (fun ω : Fin t → Ω => E.poolY x ω * E.poolS ω) ≤ t * (t - 1 + E.C) * E.w x * E.Z := by
  have hexp : ∀ ω : Fin t → Ω, E.poolY x ω * E.poolS ω =
      ∑ i, ∑ j, E.X x (ω i) * E.Zhat (ω j) := fun ω => by
    unfold poolY poolS; rw [sum_mul_sum]
  rw [Ex_congr hexp, Ex_sum]
  have hrow : ∀ i : Fin t, Ex (fun ω : Fin t → Ω => ∑ j, E.X x (ω i) * E.Zhat (ω j))
      ≤ (t - 1 + E.C) * E.w x * E.Z := by
    intro i
    rw [Ex_sum, ← add_sum_erase _ _ (mem_univ i)]
    have hdiag : Ex (fun ω : Fin t → Ω => E.X x (ω i) * E.Zhat (ω i)) ≤ E.C * E.w x * E.Z := by
      rw [Ex_pi_single i (fun a => E.X x a * E.Zhat a)]; exact E.mix' hx
    have hoff : ∑ j ∈ univ.erase i, Ex (fun ω : Fin t → Ω => E.X x (ω i) * E.Zhat (ω j))
        = (t - 1) * (E.w x * E.Z) := by
      rw [sum_congr rfl fun j hj => Ex_pi_pair (ne_of_mem_erase hj).symm (E.X x) E.Zhat]
      rw [E.mean x hx, E.Ex_Zhat, sum_const, card_erase_of_mem (mem_univ i), card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub ht, Nat.cast_one]
    rw [hoff]; nlinarith
  calc ∑ i : Fin t, Ex (fun ω : Fin t → Ω => ∑ j, E.X x (ω i) * E.Zhat (ω j))
      ≤ ∑ _i : Fin t, (t - 1 + E.C) * E.w x * E.Z := sum_le_sum fun i _ => hrow i
    _ = t * (t - 1 + E.C) * E.w x * E.Z := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Item 6(a).** `Ex (Y/S) ≥ t p / (t - 1 + C)` with `p = w x / Z`. -/
theorem pooled_lower [Nonempty Ω] {t : ℕ} (ht : 1 ≤ t) (hZ : 0 < E.Z) {x : α} (hx : x ∈ E.acc) :
    t * (E.w x / E.Z) / (t - 1 + E.C) ≤ Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω) := by
  have hC := E.one_le_C hZ
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hden : 0 < (t : ℝ) - 1 + E.C := by linarith
  set R := Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω) with hR
  have hR0 : 0 ≤ R := Ex_nonneg fun ω => div_nonneg (E.poolY_nonneg hx ω)
    ((E.poolY_nonneg hx ω).trans (E.poolY_le_poolS hx ω))
  have hcs := Ex_sq_le_ratio_mul (fun ω : Fin t → Ω => E.poolY x ω) E.poolS
    (E.poolY_nonneg hx) (E.poolY_le_poolS hx)
  rw [E.Ex_poolY hx] at hcs
  have h1 : ((t : ℝ) * E.w x) ^ 2 ≤ R * (t * (t - 1 + E.C) * E.w x * E.Z) :=
    hcs.trans (mul_le_mul_of_nonneg_left (E.Ex_poolY_mul_poolS ht hx) hR0)
  rcases (E.w_nonneg x hx).lt_or_eq with hw | hw
  · have htw : 0 < (t : ℝ) * E.w x := by positivity
    have h2 : (t : ℝ) * E.w x * (t * E.w x) ≤ (t * E.w x) * (R * (t - 1 + E.C) * E.Z) := by
      nlinarith
    have h3 := le_of_mul_le_mul_left h2 htw
    rw [div_le_iff₀ hden, mul_div_assoc', div_le_iff₀ hZ]
    linarith
  · rw [← hw]; simp only [zero_div, mul_zero]; exact hR0

/-- The inequality `exp (-u) ≤ 1 - u + u^2/2` for `u ≥ 0`. -/
lemma exp_neg_le_quadratic {u : ℝ} (hu : 0 ≤ u) : Real.exp (-u) ≤ 1 - u + u ^ 2 / 2 := by
  have hB : 0 < 1 - u + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
  have hq := Real.quadratic_le_exp_of_nonneg hu
  have h1 : 1 ≤ Real.exp u * (1 - u + u ^ 2 / 2) := by
    have : (1 + u + u ^ 2 / 2) * (1 - u + u ^ 2 / 2) = 1 + u ^ 4 / 4 := by ring
    nlinarith [mul_le_mul_of_nonneg_right hq hB.le, pow_nonneg hu 4]
  have h2 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-u) = Real.exp (-u) * 1 := (mul_one _).symm
    _ ≤ Real.exp (-u) * (Real.exp u * (1 - u + u ^ 2 / 2)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.exp (-u) * Real.exp u) * (1 - u + u ^ 2 / 2) := by ring
    _ = 1 - u + u ^ 2 / 2 := by rw [h2, one_mul]

/-- **Item 6(b), general form.** For any set `T` of coordinates of `n` independent runs, with `C ≤ 3` and
`0 < b < 1`: `Pr (∑_{j ∈ T} Zhat_j < (1-b) |T| Z) ≤ exp (-(|T| b^2/6))`. -/
theorem lower_tail_subset [Nonempty Ω] (hZ : 0 < E.Z) (hC3 : E.C ≤ 3) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) {n : ℕ} (T : Finset (Fin n)) :
    Pr (fun ω : Fin n → Ω => ∑ j ∈ T, E.Zhat (ω j) < (1 - b) * #T * E.Z) ≤
      Real.exp (-(#T * b ^ 2 / 6)) := by
  set k := b / (3 * E.Z) with hk
  have hk0 : 0 < k := by positivity
  set u : Ω → ℝ := fun a => k * E.Zhat a with hu
  have hu0 : ∀ a, 0 ≤ u a := fun a => mul_nonneg hk0.le (E.Zhat_nonneg a)
  set M := Ex (fun a => Real.exp (-u a)) with hM
  have hM0 : 0 ≤ M := Ex_nonneg fun a => (Real.exp_pos _).le
  have hMle : M ≤ Real.exp (-(b / 3) + b ^ 2 / 6) := by
    have hsec := E.second_moment
    have h1 : M ≤ Ex (fun a => 1 - k * E.Zhat a + (k ^ 2 / 2) * E.Zhat a ^ 2) := by
      refine Ex_mono fun a => ?_
      have := exp_neg_le_quadratic (hu0 a)
      simp only [hu] at this
      nlinarith
    have h2 : Ex (fun a => 1 - k * E.Zhat a + (k ^ 2 / 2) * E.Zhat a ^ 2)
        = 1 - k * E.Z + (k ^ 2 / 2) * Ex (fun a => E.Zhat a ^ 2) := by
      rw [Ex_add, Ex_sub, Ex_const, Ex_const_mul, Ex_const_mul, E.Ex_Zhat]
    have hkZ : k * E.Z = b / 3 := by rw [hk]; field_simp
    have h3 : 1 - k * E.Z + (k ^ 2 / 2) * Ex (fun a => E.Zhat a ^ 2) ≤ 1 - b / 3 + b ^ 2 / 6 := by
      have hk2 : (k ^ 2 / 2) * Ex (fun a => E.Zhat a ^ 2) ≤ (k ^ 2 / 2) * (E.C * E.Z ^ 2) :=
        mul_le_mul_of_nonneg_left hsec (by positivity)
      have e : (k ^ 2 / 2) * (E.C * E.Z ^ 2) = E.C * (k * E.Z) ^ 2 / 2 := by ring
      rw [e, hkZ] at hk2
      rw [hkZ]
      nlinarith
    have h4 := Real.add_one_le_exp (-(b / 3) + b ^ 2 / 6)
    linarith
  set a0 := (1 - b) * #T * b / 3 with ha0
  have hevent : ∀ ω : Fin n → Ω, ∑ j ∈ T, E.Zhat (ω j) < (1 - b) * #T * E.Z →
      Real.exp (-a0) ≤ ∏ j ∈ T, Real.exp (-u (ω j)) := by
    intro ω hω
    rw [← Real.exp_sum, Real.exp_le_exp, sum_neg_distrib, neg_le_neg_iff]
    have : ∑ j ∈ T, u (ω j) = k * ∑ j ∈ T, E.Zhat (ω j) := by rw [mul_sum]
    rw [this, ha0]
    have hlt := mul_lt_mul_of_pos_left hω hk0
    have e : k * ((1 - b) * #T * E.Z) = (1 - b) * #T * b / 3 := by
      rw [show k * ((1 - b) * #T * E.Z) = (1 - b) * #T * (k * E.Z) by ring, hk]; field_simp
    linarith
  calc Pr (fun ω : Fin n → Ω => ∑ j ∈ T, E.Zhat (ω j) < (1 - b) * #T * E.Z)
      ≤ Pr (fun ω : Fin n → Ω => Real.exp (-a0) ≤ ∏ j ∈ T, Real.exp (-u (ω j))) := Pr_mono hevent
    _ ≤ Ex (fun ω : Fin n → Ω => ∏ j ∈ T, Real.exp (-u (ω j))) / Real.exp (-a0) :=
        markov _ (fun ω => prod_nonneg fun j _ => (Real.exp_pos _).le) (Real.exp_pos _)
    _ = M ^ #T / Real.exp (-a0) := by
        rw [Ex_pi_prod_subset T (fun _ a => Real.exp (-u a)), prod_const]
    _ ≤ Real.exp (-(b / 3) + b ^ 2 / 6) ^ #T / Real.exp (-a0) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hM0 hMle _) (Real.exp_pos _).le
    _ = Real.exp (-(#T * b ^ 2 / 6)) := by
        rw [← Real.exp_nat_mul, ← Real.exp_sub, ha0]
        congr 1; ring

/-- **Item 6(b).** For `m` independent copies: `Pr (∑_{j<m} Zhat_j < (1-b) m Z) ≤ exp (-(m b^2/6))`. -/
theorem lower_tail [Nonempty Ω] (hZ : 0 < E.Z) (hC3 : E.C ≤ 3) {b : ℝ} (hb0 : 0 < b)
    (hb1 : b < 1) (m : ℕ) :
    Pr (fun ω : Fin m → Ω => ∑ j, E.Zhat (ω j) < (1 - b) * m * E.Z) ≤
      Real.exp (-(m * b ^ 2 / 6)) := by
  have := E.lower_tail_subset hZ hC3 hb0 hb1 (univ : Finset (Fin m))
  simpa [card_univ, Fintype.card_fin] using this

/-- **Item 6(c).** Leave-one-out upper bound:
`Ex (Y/S) ≤ t p / ((1-b)(t-1)) + t exp (-((t-1) b^2/6))`. -/
theorem pooled_upper [Nonempty Ω] {t : ℕ} (ht : 2 ≤ t) (hZ : 0 < E.Z) (hC3 : E.C ≤ 3) {b : ℝ}
    (hb0 : 0 < b) (hb1 : b < 1) {x : α} (hx : x ∈ E.acc) :
    Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω) ≤
      t * (E.w x / E.Z) / ((1 - b) * (t - 1)) + t * Real.exp (-((t - 1) * b ^ 2 / 6)) := by
  classical
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  have hcard : ∀ i : Fin t, ((#(univ.erase i) : ℕ) : ℝ) = t - 1 := fun i => by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  set thr := (1 - b) * ((t : ℝ) - 1) * E.Z with hthr
  have hthr0 : 0 < thr := by
    have : (0 : ℝ) < t - 1 := by linarith
    have : (0 : ℝ) < 1 - b := by linarith
    positivity
  have hpt : ∀ ω : Fin t → Ω, E.poolY x ω / E.poolS ω ≤
      ∑ i, (E.X x (ω i) / thr + (if ∑ j ∈ univ.erase i, E.Zhat (ω j) < thr then (1 : ℝ) else 0)) := by
    intro ω
    unfold poolY
    rw [sum_div]
    refine sum_le_sum fun i _ => ?_
    have hXi := E.X_nonneg x hx (ω i)
    have hsplit : E.poolS ω = E.Zhat (ω i) + ∑ j ∈ univ.erase i, E.Zhat (ω j) := by
      unfold poolS; exact (add_sum_erase univ (fun j => E.Zhat (ω j)) (mem_univ i)).symm
    have hrest0 : 0 ≤ ∑ j ∈ univ.erase i, E.Zhat (ω j) :=
      sum_nonneg fun j _ => E.Zhat_nonneg _
    have hSi : E.X x (ω i) ≤ E.poolS ω := by
      rw [hsplit]; linarith [E.X_le_Zhat hx (ω i)]
    by_cases hE : ∑ j ∈ univ.erase i, E.Zhat (ω j) < thr
    · simp only [hE, ite_true]
      have h1 : E.X x (ω i) / E.poolS ω ≤ 1 := div_le_one_of_le₀ hSi (hXi.trans hSi)
      have h2 : 0 ≤ E.X x (ω i) / thr := div_nonneg hXi hthr0.le
      linarith
    · simp only [hE, ite_false, add_zero]
      have hnot : thr ≤ ∑ j ∈ univ.erase i, E.Zhat (ω j) := by
        exact not_lt.1 hE
      have hS : thr ≤ E.poolS ω := by rw [hsplit]; linarith [E.Zhat_nonneg (ω i)]
      exact div_le_div_of_nonneg_left hXi hthr0 hS
  have hPr : ∀ i : Fin t, Pr (fun ω : Fin t → Ω => ∑ j ∈ univ.erase i, E.Zhat (ω j) < thr) ≤
      Real.exp (-((t - 1) * b ^ 2 / 6)) := by
    intro i
    have := E.lower_tail_subset hZ hC3 hb0 hb1 (univ.erase i)
    rw [hcard i, ← hthr] at this
    exact this
  calc Ex (fun ω : Fin t → Ω => E.poolY x ω / E.poolS ω)
      ≤ Ex (fun ω : Fin t → Ω => ∑ i, (E.X x (ω i) / thr + (if ∑ j ∈ univ.erase i, E.Zhat (ω j) < thr then (1 : ℝ) else 0))) :=
        Ex_mono hpt
    _ = ∑ i : Fin t, (E.w x / thr +
          Pr (fun ω : Fin t → Ω => ∑ j ∈ univ.erase i, E.Zhat (ω j) < thr)) := by
        rw [Ex_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [Ex_add, Ex_div_const, Ex_pi_single i (E.X x), E.mean x hx, Pr_eq_Ex]
    _ ≤ ∑ _i : Fin t, (E.w x / thr + Real.exp (-((t - 1) * b ^ 2 / 6))) :=
        sum_le_sum fun i _ => by linarith [hPr i]
    _ = t * (E.w x / E.Z) / ((1 - b) * (t - 1)) + t * Real.exp (-((t - 1) * b ^ 2 / 6)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, hthr]
        congr 1
        have : (0 : ℝ) < t - 1 := by linarith
        have : (0 : ℝ) < 1 - b := by linarith
        field_simp

end MomentEstimator

end FilteredWords
