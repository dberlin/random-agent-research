module

public import Thm5_List

/-!
# Theorem 5, matching descriptions: the single-message lower bound

`lower_bound`: with `H = k + ln D`, `s = √(H/D)`, `d = D - 8√(DH) = D(1 - 8s)`,
there is a single message with at most `exp D` reconstructions whose signed
average correlation is at least
`(1 - 1/D) (1 - exp(-exp(2 D s)/2)) ((1 - 8 s) U(D))^k`.
-/

@[expose] public section

namespace SelectiveLookup

open Real Finset
open scoped Classical BigOperators

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

theorem mem_singleValues_of_fintype {P : Type*} [Fintype P] (p : I → A → ℝ) {D : ℝ}
    (predict : P → (I → A) → Bool) (pick : (A → Bool) → P)
    (hcard : (Fintype.card P : ℝ) ≤ exp D) :
    (Finset.expect univ fun g : A → Bool => tupleCorr p (predict (pick g)) g) ∈
      singleValues p D := by
  refine ⟨Fintype.card P, fun j => predict ((Fintype.equivFin P).symm j),
    fun g => Fintype.equivFin P (pick g), hcard, ?_⟩
  simp

/-- The product of the reconstructed answers, as a prediction. -/
def recPredict (y : A → Bool) (x : I → A) : Bool := decide (∏ i, tableSign (y (x i)) < 0)

omit [Fintype A] in
theorem tableSign_recPredict (y : A → Bool) (x : I → A) :
    tableSign (recPredict y x) = ∏ i, tableSign (y (x i)) := by
  have h : |∏ i, tableSign (y (x i))| = 1 := by
    rw [abs_prod]
    exact prod_eq_one fun i _ => abs_tableSign _
  unfold recPredict
  rcases (abs_eq zero_le_one).mp h with h1 | h1 <;> rw [h1] <;> simp [tableSign]

theorem tupleCorr_recPredict (p : I → A → ℝ) (y g : A → Bool) :
    tupleCorr p (recPredict y) g = ∏ i, rowForm (p i) (flipTable g y) := by
  rw [← pathValue_one]
  unfold tupleCorr pathValue drawMass
  refine sum_congr rfl fun x _ => ?_
  rw [tableSign_recPredict, mul_one, mul_assoc, ← prod_mul_distrib]
  congr 1
  exact prod_congr rfl fun i _ => by simp [flipTable, tableSign_xor, mul_comm]

/-- If the table on the support fits into the budget, send it. -/
theorem one_mem_singleValues {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a)
    (hsum : ∀ i, ∑ a, p i a = 1) {D : ℝ} (hS : (supp p).card * log 2 ≤ D) :
    (1 : ℝ) ∈ singleValues p D := by
  let ext : ({a // a ∈ supp p} → Bool) → A → Bool := fun y a =>
    if h : a ∈ supp p then y ⟨a, h⟩ else false
  have hcard : (Fintype.card ({a // a ∈ supp p} → Bool) : ℝ) ≤ exp D := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
    push_cast
    have e : (2 : ℝ) ^ (supp p).card = exp ((supp p).card * log 2) := by
      rw [exp_nat_mul, exp_log two_pos]
    rw [e]
    exact exp_le_exp.mpr hS
  have h := mem_singleValues_of_fintype p (fun y => recPredict (ext y))
    (fun g a => g a.1) hcard
  have hval : ∀ g : A → Bool,
      tupleCorr p (recPredict (ext fun a : {a // a ∈ supp p} => g a.1)) g = 1 := by
    intro g
    rw [tupleCorr_recPredict]
    refine prod_eq_one fun i _ => ?_
    rw [← hsum i]
    refine sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ supp p
    · simp [flipTable, ext, ha, tableSign]
    · rw [p_eq_zero_of_notMem_supp hp ha i, zero_mul]
  simp only [hval] at h
  rwa [expect_const univ_nonempty] at h

/-- The list of reconstructions at a stationary point of budget `d`. -/
theorem lower_stationary {p : I → A → ℝ} (hp : ∀ i a, 0 ≤ p i a) {d D : ℝ} {m : I → ℝ}
    {v : A → ℝ} {θ : ℝ} (hst : Stationary p d m v θ) (hD1 : 1 ≤ D) {s : ℝ} (hs : 0 < s)
    (N : ℕ) (hN : ((N + 1 : ℕ) : ℝ) ≤ exp D) :
    ∃ c ∈ singleValues p D, (1 - 1 / D) * (∏ i, m i) *
      (1 - exp (-(N * ((1 / D) ^ (1 / s + 1) /
        (2 ^ (Fintype.card I + 1) * exp (s * d + (s + (1 + s) / θ) ^ 2 * d)) ^ (1 / s))))) ≤ c := by
  have hDpos : 0 < D := by linarith
  have hc0 : 0 ≤ 1 - 1 / D := sub_nonneg.mpr ((div_le_one hDpos).mpr hD1)
  have hc1 : 1 - 1 / D < 1 := by linarith [one_div_pos.mpr hDpos]
  have hm : 0 < ∏ i, m i := prod_pos fun i _ => hst.mpos i
  let S : Finset (A → Bool) :=
    univ.filter fun g : A → Bool => 1 - 1 / D ≤ ∏ i, rowForm (p i) g / m i
  have hSP : ∀ e ∈ S, (1 - 1 / D) * (∏ i, m i) ≤ ∏ i, rowForm (p i) e := by
    intro e he
    have h1 : 1 - 1 / D ≤ ∏ i, rowForm (p i) e / m i := (mem_filter.mp he).2
    rw [prod_div_distrib, le_div_iff₀ hm] at h1
    exact h1
  have hP : 0 ≤ ∑ e : A → Bool, ∏ i, rowForm (p i) e := by
    have h := tilt_mean_ge p hp (fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)
    simp only [zero_mul, add_zero, prod_const_one, one_mul, mul_zero, sum_const_zero] at h
    have h2 : (0 : ℝ) ≤ ∏ _i : I, (0 : ℝ) := prod_nonneg fun _ _ => le_rfl
    have h3 := h2.trans h
    rw [expect_eq_sum_div_card] at h3
    have hcard : (0 : ℝ) < (univ : Finset (A → Bool)).card := by
      exact_mod_cast card_pos.mpr univ_nonempty
    by_contra hneg
    exact absurd h3 (not_le.mpr (div_neg_of_neg_of_pos (not_le.mp hneg) hcard))
  obtain ⟨Y, pick, hY⟩ := exists_list (fun e => ∏ i, rowForm (p i) e) S
    ((1 - 1 / D) * (∏ i, m i)) hSP hP N
  refine ⟨Finset.expect univ fun g : A → Bool => tupleCorr p (recPredict (Y (pick g))) g,
    ⟨N + 1, fun j => recPredict (Y j), pick, hN, rfl⟩, ?_⟩
  simp only [tupleCorr_recPredict]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hc0 hm.le)) hY
  obtain ⟨Mom, hMom⟩ : ∃ Mom : ℝ,
      Mom = 2 ^ (Fintype.card I + 1) * exp (s * d + (s + (1 + s) / θ) ^ 2 * d) := ⟨_, rfl⟩
  have hMom0 : 0 < Mom := by rw [hMom]; positivity
  obtain ⟨ν, hν⟩ : ∃ ν : ℝ, ν = (S.card : ℝ) / Fintype.card (A → Bool) := ⟨_, rfl⟩
  have hev := event_prob_ge hp hst hs hc0 hc1
  rw [← hMom, sub_sub_cancel] at hev
  rw [← hMom, ← hν]
  have hL : (1 / D) ^ (1 / s + 1) / Mom ^ (1 / s) ≤ ν := by
    rw [div_le_iff₀ (rpow_pos_of_pos hMom0 _), hν, mul_comm]
    exact hev
  have hν1 : ν ≤ 1 := by
    rw [hν]
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast card_le_univ S
  have h1 : (1 - ν) ^ N ≤ (1 - (1 / D) ^ (1 / s + 1) / Mom ^ (1 / s)) ^ N :=
    pow_le_pow_left₀ (by linarith) (by linarith) N
  have h2 : (1 - (1 / D) ^ (1 / s + 1) / Mom ^ (1 / s)) ^ N ≤
      exp (-(N * ((1 / D) ^ (1 / s + 1) / Mom ^ (1 / s)))) := by
    have h3 : 1 - (1 / D) ^ (1 / s + 1) / Mom ^ (1 / s) ≤
        exp (-((1 / D) ^ (1 / s + 1) / Mom ^ (1 / s))) := by
      linarith [add_one_le_exp (-((1 / D) ^ (1 / s + 1) / Mom ^ (1 / s)))]
    calc _ ≤ exp (-((1 / D) ^ (1 / s + 1) / Mom ^ (1 / s))) ^ N :=
          pow_le_pow_left₀ (by linarith) h3 N
      _ = _ := by rw [← exp_nat_mul]; congr 1; ring
  linarith

end

end SelectiveLookup
