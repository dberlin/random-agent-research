module

public import Thm7_TrimRows
public import Thm7_Sketch

/-! # Fiber moments with a rowwise charge for the deleted mass -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Finset
open scoped BigOperators Classical

noncomputable section

variable {I A : Type*} [Fintype I] [Fintype A]

theorem small_column_budget (p : I → A → ℝ) (hp : ∀ i a, 0 ≤ p i a)
    (hrow : ∀ i, ∑ a, p i a ≤ 1) (m : I → ℝ) {R θ D : ℝ} (hR : 0 < R) (ht : 0 < θ)
    (hm : ∀ i, 1 ≤ R * m i) (hcol : ∀ a, θ * R^2 * (∑ i, p i a) ≤ 1)
    (hD : 2 * D ≤ θ * Fintype.card I) :
    (∑ a, Real.log (Real.cosh (θ * ∑ i, p i a / m i))) ≤ θ * Fintype.card I - D := by
  have hm0 (i : I) : 0 < m i := pos_of_mul_pos_right (zero_lt_one.trans_le (hm i)) hR.le
  have hi (i : I) (a : A) : p i a / m i ≤ R * p i a := by
    rw [div_le_iff₀ (hm0 i)]
    linarith only [mul_le_mul_of_nonneg_right (hm i) (hp i a)]
  have hpt (a : A) : Real.log (Real.cosh (θ * ∑ i, p i a / m i)) ≤
      θ * (∑ i, p i a) / 2 := by
    let v := θ * ∑ i, p i a / m i
    have hv0 : 0 ≤ v := mul_nonneg ht.le (sum_nonneg fun i _ => div_nonneg (hp i a) (hm0 i).le)
    have hv : v ≤ θ * (R * ∑ i, p i a) := by
      refine mul_le_mul_of_nonneg_left ?_ ht.le
      rw [mul_sum]
      exact sum_le_sum fun i _ => hi i a
    have hvR : v * R ≤ 1 := by
      linarith only [mul_le_mul_of_nonneg_right hv hR.le, hcol a]
    have h1 := Real.log_le_log (Real.cosh_pos v) (Real.cosh_le_exp_half_sq v)
    rw [Real.log_exp] at h1
    have h2 := mul_le_mul_of_nonneg_left hv hv0
    have h3 := mul_le_mul_of_nonneg_right hvR
      (show 0 ≤ θ * ∑ i, p i a from mul_nonneg ht.le (sum_nonneg fun i _ => hp i a))
    change Real.log (Real.cosh v) ≤ _
    linarith only [h1, h2, h3]
  refine (sum_le_sum (fun a _ => hpt a)).trans ?_
  rw [← sum_div, ← mul_sum, sum_comm]
  have h : ∑ i, ∑ a, p i a ≤ (Fintype.card I : ℝ) := by
    simpa using (sum_le_sum (s := univ) (fun i _ => hrow i))
  linarith only [mul_le_mul_of_nonneg_left h ht.le, hD]

variable {b B d : ℕ}

theorem deleted_close (P : Fin B → Word b → ℝ) (D : Fin B → Finset (Word b))
    (hp : ∀ i a, 0 ≤ P i a) (i : Fin B) (g : Word b → Bool) :
    |rowForm (P i) g| ≤ |rowForm (retained P D i) g| + ∑ a ∈ D i, P i a := by
  have he : rowForm (P i) g = rowForm (retained P D i) g +
      ∑ a ∈ D i, P i a * tableSign (g a) := by
    have h : D i = univ.filter (· ∈ D i) := by simp
    unfold rowForm
    conv_rhs => rhs; rw [h, sum_filter]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun a _ => by unfold retained; split_ifs <;> simp
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (abs_sum_le_sum_abs _ _).trans ?_
  exact sum_le_sum fun a _ => by rw [abs_mul, abs_tableSign, abs_of_nonneg (hp i a), mul_one]

set_option maxHeartbeats 800000 in
theorem sketch_trim_bound {G : Type*} [AddCommGroup G] (u : Addr b B → G)
    (v : (Word b → Bool) → G) (w : G) (C : Circuit b B d) (hC : C.WF) (q : ℕ)
    (hq : C.GroupOrderLe q) (π : PA b B) (X : Addr b B) (hX : π.Agrees X)
    (S : Finset (Fin B)) (Hub : ℕ → Finset ℕ) (Φ : Finset (Fin B × Fin b))
    {R θ D : ℝ} (hR : 0 < R) (hθ : 4 ≤ θ) (hD0 : 0 ≤ D)
    (hD : 2 * D ≤ θ * (freeRows (freeBits π S)).card)
    (hscale : 4 * θ * R^4 * B ≤ 2^b)
    (hcap : ∀ i ∈ freeRows (freeBits π S), ∀ a,
      rowLaw (freeBits π S) X i a ≤ R * (2 * (R * (B / (2 : ℝ)^b))))
    (hP : (2 : ℝ) ^ (liveGates C π S).card * (max 4 q : ℕ) ^ knownTotal C (liveGates C π S) Hub *
        2 ^ hubTotal C Hub * (Real.exp C.outputCost * (q + 2 ^ (freeBits π S).card + 1)) ≤
          Real.exp D) :
    sketchCubeCorr u v w C (freeBits π S) X ≤
      Real.exp (hubTotal C Hub * Real.log 2 + (2 - Real.log R) * (freeRows (freeBits π S)).card) *
        penalty Φ (freeBits π S) X R := by
  obtain ⟨P, hPcard, hPmem⟩ := CubeBound.cube_count_live C hC q hq π X hX S Hub
  have hPD : (P.card : ℝ) ≤ Real.exp D := by
    refine le_trans ?_ hP
    have h1 : (P.card : ℝ) ≤ ((2 ^ (liveGates C π S).card *
        (max 4 q) ^ knownTotal C (liveGates C π S) Hub * 2 ^ hubTotal C Hub *
          outOpts C (cubeOf (freeBits π S) X) : ℕ) : ℝ) := by exact_mod_cast hPcard
    refine h1.trans ?_
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (CubeBound.outOpts_le C hC q hq _ X) (by positivity)
  set F := freeBits π S
  let J := freeRows F
  let A := bothCuts Φ F X R
  let p := rowLaw F X
  let m : ↥J → ℝ := fun i => charge p A R i.1 / R
  let δ : ↥J → ℝ := fun i => ∑ a ∈ A i.1, p i.1 a
  let P' : ↥J → Word b → ℝ := fun i => retained p A i.1
  have hp : ∀ i a, 0 ≤ p i a := rowLaw_nonneg _ _
  have hp' : ∀ i a, 0 ≤ P' i a := fun i => retained_nn p A hp i.1
  have hδ : ∀ i, 0 ≤ δ i := fun i => sum_nonneg fun a _ => hp i.1 a
  have hc (i : ↥J) : 1 ≤ R * m i := by
    unfold m; rw [mul_div_cancel₀ _ hR.ne']; exact charge_one_le p A hp hR.le i.1
  have hm (i : ↥J) : 0 < m i := pos_of_mul_pos_right (zero_lt_one.trans_le (hc i)) hR.le
  have hrow (i : ↥J) : ∑ a, P' i a ≤ 1 := by
    refine le_trans ?_ (rowLaw_sum F X i.1).le
    exact sum_le_sum fun a _ => by unfold P' retained p; split <;> simp [rowLaw_nonneg]
  have ht : 0 < θ := by linarith
  have hcol (a : Word b) : θ * R^2 * (∑ i, P' i a) ≤ 1 := by
    rw [show ∑ i, P' i a = ∑ i ∈ J, retained p A i a from sum_coe_sort J (fun i => retained p A i a)]
    refine (mul_le_mul_of_nonneg_left (penalty_pool Φ F X hR hcap a) (by positivity : 0 ≤ θ * R^2)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hscale]
  have hcard : Fintype.card ↥J = J.card := Fintype.card_coe _
  have hD' : 2 * D ≤ θ * Fintype.card ↥J := by rw [hcard]; exact hD
  have hbudget := small_column_budget P' hp' hrow m hR ht hc hcol hD'
  have hexp : 2 * Fintype.card ↥J * Real.log 2 / θ + 4 * D / θ ^ 2 ≤ (Fintype.card ↥J : ℝ) := by
    have hk := Nat.cast_nonneg (α := ℝ) (Fintype.card ↥J)
    have h1 : 2 * Fintype.card ↥J * Real.log 2 / θ ≤ (Fintype.card ↥J : ℝ) / 2 := by
      rw [div_le_iff₀ ht]
      linarith only [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le hk,
        mul_le_mul_of_nonneg_left hθ hk, hk]
    have h2 : 4 * D / θ ^ 2 ≤ (Fintype.card ↥J : ℝ) / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hD', mul_le_mul_of_nonneg_left hθ (mul_nonneg ht.le hk)]
    linarith only [h1, h2]
  have hprod : (∏ i, (m i * Real.exp (δ i / m i))) ≤
      penalty Φ F X R * Real.exp ((1 - Real.log R) * J.card) := by
    calc (∏ i, (m i * Real.exp (δ i / m i)))
        ≤ ∏ i : ↥J, (charge p A R i.1 * Real.exp (1 - Real.log R)) := by
          refine prod_le_prod₀ (fun i _ => mul_nonneg (hm i).le (Real.exp_pos _).le) fun i _ => ?_
          have h1 : δ i ≤ m i := by
            unfold m δ charge; rw [le_div_iff₀ hR]; linarith only
          refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((div_le_one (hm i)).mpr h1))
            (hm i).le).trans ?_
          rw [Real.exp_sub, Real.exp_log hR]; unfold m; exact le_of_eq (by ring)
      _ = _ := by
          rw [prod_mul_distrib, prod_coe_sort J (charge p A R), prod_const, card_univ, hcard,
            ← Real.exp_nat_mul, mul_comm (J.card : ℝ)]
          rfl
  rw [Real.exp_add, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), mul_assoc]
  refine sketch_le_of_family u v w C F X Hub P hPmem hPD ?_
  intro Q _ domain predict selected owner hmem hpart K hK hQ
  have key := fiber_tilt_trim (fun x : ↥J → Word b => u (cubeProj F X x)) (fun g => w - v g)
    (fun i : ↥J => p i.1) P' (fun i => hp i.1) hp' δ hδ
    (fun i => deleted_close p A hp i.1) domain predict selected owner hmem hpart hK m hm hθ hD0
    hbudget hQ
  refine key.trans ?_
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg K))
    (Real.exp_le_exp.mpr hexp) (Real.exp_pos _).le
    (by have := penalty_pos Φ F X hR.le; positivity)).trans ?_
  rw [hcard]
  change _ ≤ (K : ℝ) * (Real.exp ((2 - Real.log R) * J.card) * penalty Φ F X R)
  rw [show (2 - Real.log R) * J.card = (1 - Real.log R) * J.card + J.card by ring, Real.exp_add]
  exact le_of_eq (by ring)

end

end SelectiveLookup.Thm7
