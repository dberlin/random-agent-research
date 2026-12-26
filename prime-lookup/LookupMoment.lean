module

public import Mathlib

@[expose] public section

namespace PrimeLookup

open Finset
open scoped Classical

noncomputable section

variable {Ω I E : Type*} [Fintype Ω] [Fintype E]

/-- Uniform probability of a wire's enable event. -/
def enableProb (p : Ω → Prop) : ℝ :=
  ((univ.filter p).card : ℝ) / Fintype.card Ω

/-- Number of live wires, counting repeated wires as distinct elements of `E`. -/
def liveCount (live : E → I → Ω → Prop) (i : I) (x : Ω) : ℕ :=
  (univ.filter fun e => live e i x).card

/-- Raw uniform moment, before taking the root. -/
def liveMoment (r : ℕ) (live : E → I → Ω → Prop) (i : I) : ℝ :=
  (∑ x, (liveCount live i x : ℝ) ^ r) / Fintype.card Ω

theorem liveMoment_nonneg (r : ℕ) (live : E → I → Ω → Prop) (i : I) :
    0 ≤ liveMoment r live i := by
  unfold liveMoment
  positivity

omit [Fintype E] in
private theorem indicator_minkowski {r : ℕ} (hr : 1 ≤ r) (p : E → Ω → Prop) (s : Finset E) :
    (∑ x, (∑ e ∈ s, if p e x then (1 : ℝ) else 0) ^ r) ^ (1 / (r : ℝ)) ≤
      ∑ e ∈ s, ((univ.filter (p e)).card : ℝ) ^ (1 / (r : ℝ)) := by
  have hr0 : r ≠ 0 := by omega
  have hpos : (r : ℝ)⁻¹ ≠ 0 := by positivity
  induction s using Finset.induction_on with
  | empty => simp [zero_pow hr0, Real.zero_rpow hpos]
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    have h := Real.Lp_add_le_of_nonneg (univ : Finset Ω)
      (f := fun x => if p a x then (1 : ℝ) else 0)
      (g := fun x => ∑ e ∈ s, if p e x then (1 : ℝ) else 0)
      (p := (r : ℝ)) (by exact_mod_cast hr)
      (by intros; split <;> norm_num)
      (by intro x _; apply sum_nonneg; intros; split <;> norm_num)
    simp only [Real.rpow_natCast] at h
    refine h.trans (add_le_add ?_ ih)
    simp only [ite_pow, one_pow, zero_pow hr0, sum_boole, le_refl]

/-- The one-pointer estimate uses only the marginal probabilities. -/
theorem liveMoment_root_le {r : ℕ} (hr : 1 ≤ r) (live : E → I → Ω → Prop) (i : I) :
    liveMoment r live i ^ (1 / (r : ℝ)) ≤
      ∑ e, enableProb (live e i) ^ (1 / (r : ℝ)) := by
  have h := indicator_minkowski hr (fun e => live e i) univ
  simp only [sum_boole] at h
  unfold liveMoment liveCount enableProb
  simp only [Real.div_rpow (by positivity : 0 ≤ (↑(univ.filter _).card : ℝ))
    (Nat.cast_nonneg (Fintype.card Ω))]
  rw [Real.div_rpow (by positivity) (by positivity), ← sum_div]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Group arities into intervals of length `r`: on block `q` the root probability
is at most `2⁻ᑫ`, while the arity is at most `r (q+1) ≤ r 2^q`. -/
theorem arity_root_le {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    (n : ℝ) * (1 / (2 : ℝ) ^ (n - 1)) ^ (1 / (r : ℝ)) ≤ r := by
  let q := (n - 1) / r
  have hq : r * q ≤ n - 1 := Nat.mul_div_le _ _
  have hn : n ≤ r * 2 ^ q := by
    have hmod := Nat.mod_lt (n - 1) hr
    have hd : r * q + (n - 1) % r = n - 1 := Nat.div_add_mod _ _
    calc
      n ≤ r * (q + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      _ ≤ r * 2 ^ q := Nat.mul_le_mul_left _ Nat.lt_two_pow_self
  have hpow : 1 / (2 : ℝ) ^ (n - 1) ≤ (1 / (2 : ℝ) ^ q) ^ r := by
    rw [div_pow, one_pow, ← pow_mul, Nat.mul_comm q r]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hq)
  have hroot := Real.rpow_le_rpow (by positivity) hpow (by positivity : 0 ≤ 1 / (r : ℝ))
  rw [one_div (r : ℝ), Real.pow_rpow_inv_natCast (by positivity) (by omega), ← one_div] at hroot
  refine (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg n)).trans ?_
  rw [← div_eq_mul_one_div, div_le_iff₀ (by positivity)]
  exact_mod_cast hn

variable [Fintype I]

/-- Total root-moment cost is at most `r` per wire, uniformly in all arities.
No joint distribution hypothesis is needed. -/
theorem sum_liveMoment_le {r : ℕ} (hr : 1 ≤ r) (A : E → Finset I)
    (live : E → I → Ω → Prop)
    (hoff : ∀ e i, i ∉ A e → ∀ x, ¬ live e i x)
    (hprob : ∀ e i, i ∈ A e → enableProb (live e i) ≤ 1 / (2 : ℝ) ^ ((A e).card - 1)) :
    ∑ i, liveMoment r live i ^ (1 / (r : ℝ)) ≤ (r : ℝ) * Fintype.card E := by
  refine (sum_le_sum fun i _ => liveMoment_root_le hr live i).trans ?_
  rw [sum_comm]
  have hwire (e : E) : ∑ i, enableProb (live e i) ^ (1 / (r : ℝ)) ≤ r := by
    rw [← sum_subset (subset_univ (A e)) (by
      intro i _ hi
      simp [enableProb, hoff e i hi, Real.zero_rpow (by positivity : (r : ℝ)⁻¹ ≠ 0)])]
    refine (sum_le_sum fun i hi => Real.rpow_le_rpow (by unfold enableProb; positivity)
      (hprob e i hi) (by positivity : 0 ≤ 1 / (r : ℝ))).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact arity_root_le hr _
  simpa only [sum_const, card_univ, nsmul_eq_mul, mul_comm] using
    sum_le_sum (s := univ) fun e _ => hwire e

/-- At least `t` indices meet the order-statistic bound, including ties. -/
theorem exists_cheap_subset (f : I → ℝ) (hf : ∀ i, 0 ≤ f i) {W : ℝ}
    (hs : ∑ i, f i ≤ W) {t : ℕ} (ht : t ≤ Fintype.card I) :
    ∃ s : Finset I, s.card = t ∧ ∀ i ∈ s, f i ≤ W / (↑(Fintype.card I - t + 1) : ℝ) := by
  let d := Fintype.card I - t + 1
  let p := fun i => f i ≤ W / (d : ℝ)
  have hcard : t ≤ (univ.filter p).card := by
    by_contra! h
    let b := univ.filter fun i => ¬ p i
    have hb : d ≤ b.card := by
      have he : (univ.filter p).card + b.card = Fintype.card I :=
        (card_filter_add_card_filter_not p).trans card_univ
      unfold d
      omega
    obtain ⟨u, hu, huc⟩ := exists_subset_card_eq hb
    have hd : 0 < d := Nat.succ_pos _
    have hlt : ∑ _i ∈ u, W / (d : ℝ) < ∑ i ∈ u, f i := by
      apply sum_lt_sum_of_nonempty (card_pos.mp (huc.symm ▸ hd))
      exact fun i hi => lt_of_not_ge (mem_filter.mp (hu hi)).2
    rw [sum_const, huc, nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)] at hlt
    exact (hs.trans_lt (hlt.trans_le (sum_le_univ_sum_of_nonneg hf))).false
  obtain ⟨s, hsub, he⟩ := exists_subset_card_eq hcard
  exact ⟨s, he, fun i hi => (mem_filter.mp (hsub hi)).2⟩

/-- The selected pointers have a simultaneous raw moment bound, ready to plug
into a per-pointer entropy estimate. -/
theorem exists_cheap_liveMoment {r : ℕ} (hr : 1 ≤ r) (A : E → Finset I)
    (live : E → I → Ω → Prop)
    (hoff : ∀ e i, i ∉ A e → ∀ x, ¬ live e i x)
    (hprob : ∀ e i, i ∈ A e → enableProb (live e i) ≤ 1 / (2 : ℝ) ^ ((A e).card - 1))
    {t : ℕ} (ht : t ≤ Fintype.card I) :
    ∃ s : Finset I, s.card = t ∧ ∀ i ∈ s, liveMoment r live i ≤
      ((r : ℝ) * Fintype.card E / (↑(Fintype.card I - t + 1) : ℝ)) ^ r := by
  obtain ⟨s, hs, h⟩ := exists_cheap_subset _
    (fun i => Real.rpow_nonneg (liveMoment_nonneg r live i) _)
    (sum_liveMoment_le hr A live hoff hprob) ht
  refine ⟨s, hs, fun i hi => ?_⟩
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (liveMoment_nonneg r live i) _) (h i hi) r
  rwa [one_div (r : ℝ), Real.rpow_inv_natCast_pow (liveMoment_nonneg r live i) (by omega)] at hpow

end

end PrimeLookup
