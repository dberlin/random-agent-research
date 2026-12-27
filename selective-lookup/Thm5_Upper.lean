module

public import Thm5_Optimizer

/-!
# Theorem 5: basic facts on `U(D)` and the upper estimate
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

theorem Urate_nonneg {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {D : ℝ} (hD : 0 ≤ D) :
    0 ≤ Urate p D := by
  obtain ⟨z, hz, hmax⟩ := exists_max p hD
  rw [Urate_eq_of_max hp hz hmax]
  exact rpow_nonneg (prodMean_nonneg hp fun a => (hz.1 a).1) _

theorem Urate_le_one {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a, p i a = 1)
    {D : ℝ} (hD : 0 ≤ D) : Urate p D ≤ 1 := by
  obtain ⟨z, hz, hmax⟩ := exists_max p hD
  rw [Urate_eq_of_max hp hz hmax]
  exact rpow_le_one (prodMean_nonneg hp fun a => (hz.1 a).1)
    (prodMean_le_one hp hsum (fun a => (hz.1 a).1) fun a => (hz.1 a).2) (by positivity)

/-- If the table on the support fits into the budget, `U(D) = 1`. -/
theorem Urate_eq_one {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) (hsum : ∀ i, ∑ a, p i a = 1)
    {D : ℝ} (hS : (supp p).card * log 2 ≤ D) : Urate p D = 1 := by
  let z : A → ℝ := fun a => if a ∈ supp p then 1 else 0
  have hz : z ∈ feasible A D := by
    refine ⟨fun a => ?_, ?_⟩
    · by_cases ha : a ∈ supp p <;> simp [z, ha]
    · refine le_trans (le_of_eq ?_) hS
      rw [← nsmul_eq_mul, ← sum_const, Jcost]
      simp only [z]
      rw [← sum_filter_add_sum_filter_not univ (fun a => a ∈ supp p)]
      have h1 : ∑ a ∈ univ.filter (fun a => a ∈ supp p), Ient (if a ∈ supp p then 1 else 0) =
          ∑ _a ∈ supp p, log 2 := by
        rw [filter_mem_eq_inter, univ_inter]
        exact sum_congr rfl fun a ha => by simp [ha]
      have h2 : ∑ a ∈ univ.filter (fun a => a ∉ supp p), Ient (if a ∈ supp p then 1 else 0) = 0 :=
        sum_eq_zero fun a ha => by simp [(mem_filter.mp ha).2]
      rw [h1, h2, add_zero]
  have hrow : ∀ i, rowMean p z i = 1 := fun i => by
    rw [← hsum i]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ supp p
    · simp [z, ha]
    · simp [z, ha, p_eq_zero_of_notMem_supp hp ha i]
  have hprod : prodMean p z = 1 := prod_eq_one fun i _ => hrow i
  rw [Urate_eq_of_max hp hz fun z' hz' => hprod ▸
    prodMean_le_one hp hsum (fun a => (hz'.1 a).1) fun a => (hz'.1 a).2, hprod, one_rpow]

/-- Scaling a feasible vector: `U(d) ≥ (d/D) U(D)`. -/
theorem Urate_scale [Nonempty I] {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {d D : ℝ}
    (hd : 0 ≤ d) (hdD : d ≤ D) (hD : 0 < D) : d / D * Urate p D ≤ Urate p d := by
  obtain ⟨z, hz, hmax⟩ := exists_max p hD.le
  obtain ⟨z', hz', hmax'⟩ := exists_max p hd
  rw [Urate_eq_of_max hp hz hmax, Urate_eq_of_max hp hz' hmax']
  have hlam0 : 0 ≤ d / D := div_nonneg hd hD.le
  have hlam1 : d / D ≤ 1 := (div_le_one hD).mpr hdD
  have hk : Fintype.card I ≠ 0 := Fintype.card_ne_zero
  have hf : (fun a => d / D * z a) ∈ feasible A d := by
    refine ⟨fun a => ⟨mul_nonneg hlam0 (hz.1 a).1, ?_⟩, ?_⟩
    · exact (mul_le_of_le_one_left (hz.1 a).1 hlam1).trans (hz.1 a).2
    · calc Jcost (fun a => d / D * z a) ≤ ∑ a, d / D * Ient (z a) :=
            sum_le_sum fun a _ => Ient_scale_le (hz.1 a).1 (hz.1 a).2 hlam0 hlam1
        _ = d / D * Jcost z := by rw [Jcost, mul_sum]
        _ ≤ d / D * D := mul_le_mul_of_nonneg_left hz.2 hlam0
        _ = d := div_mul_cancel₀ _ hD.ne'
  have hprod : prodMean p (fun a => d / D * z a) = (d / D) ^ Fintype.card I * prodMean p z := by
    unfold prodMean
    rw [← card_univ, ← prod_const, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    unfold rowMean
    rw [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  have h1 := hmax' _ hf
  rw [hprod] at h1
  calc d / D * prodMean p z ^ (1 / (Fintype.card I : ℝ))
      = ((d / D) ^ Fintype.card I * prodMean p z) ^ (1 / (Fintype.card I : ℝ)) := by
        rw [mul_rpow (by positivity) (prodMean_nonneg hp fun a => (hz.1 a).1), one_div,
          pow_rpow_inv_natCast hlam0 hk]
    _ ≤ _ := rpow_le_rpow (mul_nonneg (by positivity)
        (prodMean_nonneg hp fun a => (hz.1 a).1)) h1 (by positivity)

omit [Fintype I] [Fintype A] in
theorem abs_tableSign (b : Bool) : |tableSign b| = 1 := by cases b <;> simp [tableSign]

theorem sum_drawMass {p : I → A → ℝ} (hsum : ∀ i, ∑ a, p i a = 1) :
    ∑ x : I → A, drawMass p x = 1 := by
  unfold drawMass
  rw [← Fintype.prod_sum (fun i a => p i a)]
  exact prod_eq_one fun i _ => hsum i

theorem abs_tupleCorr_le_one {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) (f : (I → A) → Bool) (g : A → Bool) :
    |tupleCorr p f g| ≤ 1 := by
  rw [← sum_drawMass hsum]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun x _ => ?_))
  rw [abs_mul, abs_mul, abs_tableSign, abs_prod]
  simp only [abs_tableSign, prod_const_one, mul_one]
  exact abs_of_nonneg (prod_nonneg fun i _ => hp i _)

/-- The upper estimate at a stationary point: the paper's
`U(D)^k exp(h ln 2 + (k ln 2 + D(1 - t/θ))/t)` with `t = 2⌊θ/2⌋`. -/
theorem upper_stationary {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {D : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (hst : Stationary p D m v θ) (hθ : 4 ≤ θ) {n h : ℕ}
    (hn : (n : ℝ) ≤ exp D) {domain : Fin n → Set (I → A)} (predict : Fin n → (I → A) → Bool)
    {selected : (A → Bool) → Finset (Fin n)} {owner : (A → Bool) → (I → A) → Fin n}
    (hsel : IsSelection domain selected owner h) :
    (𝔼 g, |tupleCorr p (fun x => predict (owner g x) x) g|) ≤
      2 ^ h * ((∏ i, m i) * exp (2 * Fintype.card I / (θ - 2))) := by
  obtain ⟨hΨ, hD0, h2D⟩ := stationary_budget p hp m hst.mpos v hst.θpos hst.hv hst.hrow hst.hD
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = 2 * ⌊θ / 2⌋₊ := ⟨_, rfl⟩
  have hqle : (q : ℝ) ≤ θ := by
    have := Nat.floor_le (by linarith : 0 ≤ θ / 2)
    rw [hq]; push_cast; linarith
  have hqgt : θ - 2 < q := by
    have := Nat.lt_floor_add_one (θ / 2)
    rw [hq]; push_cast; linarith
  have hqpos : 0 < q := by
    have : (0 : ℝ) < q := by linarith
    exact_mod_cast this
  have heven : Even q := by rw [hq]; exact even_two_mul _
  have h1 := partitionCorrelation_le_budget p hp domain predict selected owner hsel.mem
    hsel.part (K := 2 ^ h) hsel.card hqpos heven m hst.mpos v hqle hst.hv hΨ.le
  refine (le_trans (le_of_eq rfl) h1).trans ?_
  have hX : 0 < ∏ i, m i := prod_pos fun i _ => hst.mpos i
  have hθpos : 0 < θ := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hqpos
  have e1 : D - q * D / θ ≤ Fintype.card I := by
    have h3 : D - q * D / θ = D * (θ - q) / θ := by field_simp
    rw [h3, div_le_iff₀ hθpos]
    have h4 : D * (θ - q) ≤ D * 2 := mul_le_mul_of_nonneg_left (by linarith) hD0
    linarith
  have e2 : (2 : ℝ) * Fintype.card I ≤ q * (2 * Fintype.card I / (θ - 2)) := by
    have h3 : (1 : ℝ) ≤ q / (θ - 2) := (one_le_div (by linarith)).mpr hqgt.le
    calc (2 : ℝ) * Fintype.card I = 2 * Fintype.card I * 1 := (mul_one _).symm
      _ ≤ 2 * Fintype.card I * (q / (θ - 2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by ring
  have e3 : (2 : ℝ) ^ Fintype.card I = exp (Fintype.card I * log 2) := by
    rw [exp_nat_mul, exp_log two_pos]
  have hlog2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
  have hk0 : (0 : ℝ) ≤ Fintype.card I := by positivity
  have hY : 0 ≤ (∏ i, m i) * exp (2 * Fintype.card I / (θ - 2)) := by positivity
  have inner : (Fintype.card (Fin n) : ℝ) *
      ((∏ i, m i ^ q) * (2 : ℝ) ^ Fintype.card I * exp (-(q : ℝ) * D / θ)) ≤
      ((∏ i, m i) * exp (2 * Fintype.card I / (θ - 2))) ^ q := by
    rw [Fintype.card_fin, prod_pow, mul_pow, ← exp_nat_mul, e3]
    calc (n : ℝ) * ((∏ i, m i) ^ q * exp (Fintype.card I * log 2) * exp (-(q : ℝ) * D / θ))
        ≤ exp D * ((∏ i, m i) ^ q * exp (Fintype.card I * log 2) * exp (-(q : ℝ) * D / θ)) :=
          mul_le_mul_of_nonneg_right hn (by positivity)
      _ = (∏ i, m i) ^ q * exp (D + Fintype.card I * log 2 + -(q : ℝ) * D / θ) := by
          rw [exp_add, exp_add]; ring
      _ ≤ (∏ i, m i) ^ q * exp (q * (2 * Fintype.card I / (θ - 2))) := by
          refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
          have h5 : (Fintype.card I : ℝ) * log 2 ≤ Fintype.card I :=
            mul_le_of_le_one_right hk0 hlog2
          have h6 : -(q : ℝ) * D / θ = -(q * D / θ) := by ring
          linarith
  push_cast
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ (((∏ i, m i) * exp (2 * Fintype.card I / (θ - 2))) ^ q) ^ (1 / (q : ℝ)) :=
        rpow_le_rpow (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg
          (prod_nonneg fun i _ => pow_nonneg (hst.mpos i).le _) (by positivity))
          (by positivity))) inner (by positivity)
    _ = _ := by rw [one_div, pow_rpow_inv_natCast hY hqpos.ne']

/-- **Upper estimate of Theorem 5**, for every list and every selection rule. -/
theorem upper_bound [Nonempty I] {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) {T D : ℝ} {h : ℕ} (hT : 2 ≤ T)
    (hD : T * Fintype.card I ≤ D) (hh : T * h ≤ Fintype.card I) {c : ℝ}
    (hc : c ∈ absValues p D h) :
    0 ≤ c ∧ c ≤ (exp (2 / (T - 1)) * Urate p D) ^ Fintype.card I := by
  obtain ⟨n, domain, predict, selected, owner, hn, hsel, rfl⟩ := hc
  have hk1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hDpos : 0 < D := by nlinarith
  refine ⟨expect_nonneg fun g _ => abs_nonneg _, ?_⟩
  by_cases hS : (supp p).card * log 2 ≤ D
  · rw [Urate_eq_one hp hsum hS, mul_one]
    exact (expect_le univ_nonempty fun g _ => abs_tupleCorr_le_one hp hsum _ g).trans
      (one_le_pow₀ (one_le_exp (by apply div_nonneg <;> linarith)))
  · obtain ⟨m, v, θ, hst⟩ := exists_stationary hp hsum hDpos (not_le.mp hS)
    obtain ⟨-, -, h2D⟩ := stationary_budget p hp m hst.mpos v hst.θpos hst.hv hst.hrow hst.hD
    have hθ : 2 * T ≤ θ := by
      by_contra hcon
      have : θ * Fintype.card I < 2 * T * Fintype.card I :=
        mul_lt_mul_of_pos_right (not_le.mp hcon) (by linarith)
      linarith
    have hX : 0 < ∏ i, m i := prod_pos fun i _ => hst.mpos i
    have hk : Fintype.card I ≠ 0 := Fintype.card_ne_zero
    have hU : Urate p D ^ Fintype.card I = ∏ i, m i := by
      rw [hst.Urate_eq hp, one_div, rpow_inv_natCast_pow hX.le hk]
    refine (upper_stationary hp hst (by linarith) hn predict hsel).trans ?_
    rw [mul_pow, hU, ← exp_nat_mul]
    have hT1 : 0 < T - 1 := by linarith
    have h2h : (2 : ℝ) ^ h ≤ exp (Fintype.card I / (T - 1)) := by
      have e : (2 : ℝ) ^ h = exp (h * log 2) := by rw [exp_nat_mul, exp_log two_pos]
      rw [e, exp_le_exp]
      have hlog2 : log 2 ≤ 1 := by linarith [log_two_lt_d9]
      have h3 : (h : ℝ) * log 2 ≤ h := mul_le_of_le_one_right (by positivity) hlog2
      have h4 : (h : ℝ) ≤ Fintype.card I / (T - 1) := by
        rw [le_div_iff₀ hT1]
        nlinarith [(by positivity : (0 : ℝ) ≤ h)]
      linarith
    have h5 : exp (2 * Fintype.card I / (θ - 2)) ≤ exp (Fintype.card I / (T - 1)) := by
      rw [exp_le_exp, div_le_div_iff₀ (by linarith) hT1]
      nlinarith
    calc (2 : ℝ) ^ h * ((∏ i, m i) * exp (2 * Fintype.card I / (θ - 2)))
        ≤ exp (Fintype.card I / (T - 1)) * ((∏ i, m i) * exp (Fintype.card I / (T - 1))) :=
          mul_le_mul h2h (mul_le_mul_of_nonneg_left h5 hX.le) (by positivity) (by positivity)
      _ = exp (Fintype.card I * (2 / (T - 1))) * ∏ i, m i := by
          rw [show (Fintype.card I : ℝ) * (2 / (T - 1)) =
            Fintype.card I / (T - 1) + Fintype.card I / (T - 1) by ring, exp_add]
          ring

/-- The supremum defining `U(D)` is attained. -/
theorem theorem5_max : Theorem5Max := by
  intro k M p D _ hp _ hD
  obtain ⟨z, hz, hmax⟩ := exists_max p hD
  refine ⟨z, hz, (Urate_eq_of_max hp hz hmax).symm, fun z' hz' => ?_⟩
  exact rpow_le_rpow (prodMean_nonneg hp fun a => (hz'.1 a).1) (hmax z' hz') (by positivity)

end

end SelectiveLookup
