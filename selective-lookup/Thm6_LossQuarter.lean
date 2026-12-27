module

public import Thm6_Cost
public import Thm6_Numerics

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm6

open Finset Filter
open scoped Classical

noncomputable section

/-- The loss in nats for fourth-root advantage, uniformly in the pins and depth. -/
def quarterLoss (k b : ℕ) (c α : ℝ) : ℝ :=
  c * d1 k b * Real.log 2 / 2 - Real.log α

theorem quarter_budget {b B k h : ℕ} (C : Circuit b B 6)
    (free : Finset (Fin B × Fin b)) (pin : Fin B → Word b)
    {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (hτ : tau k b free.card h c ≤ 1 / 16)
    (hs : Separated C free pin h (tau k b free.card h c))
    (L : Finset (Finset (Fin B → Word b) × ((Fin B → Word b) → Bool)))
    (hsel : α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin h L
      (tau k b free.card h c ^ (1 / 4 : ℝ)) Y).card : ℝ)) :
    2 ^ b * Real.log 2 - quarterLoss k b c α ≤ Real.log L.card := by
  let t := tau k b free.card h c
  let δ := t ^ (1 / 4 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos two_pos _
  have hd : 0 < δ := Real.rpow_pos_of_pos ht _
  have hd4 : δ ^ 4 = t := by
    unfold δ
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le]
    norm_num
  change t ≤ _ at hτ
  have hd2 : δ ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (δ ^ 2 - 1 / 4)]
  have hdt : t ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hbound := (theorem6Cost b B C free pin h t ht.le (by linarith) hs L α δ hd
    (by nlinarith) hsel).1 (by nlinarith)
  rw [div_le_iff₀ (by linarith)] at hbound
  have hle : α * 2 ^ 2 ^ b * δ ^ 2 ≤ L.card := by
    have hmul := mul_le_mul_of_nonneg_left (show δ ^ 2 ≤ 4 * δ ^ 2 - t by linarith)
      (show (0 : ℝ) ≤ α * 2 ^ 2 ^ b by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) L.card) ht.le]
  have hl := Real.log_le_log (by positivity) hle
  have hlogt : Real.log t = -(c * (dStar k b free.card h - x0 k b)) * Real.log 2 :=
    Real.log_rpow two_pos _
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hα.ne' (by positivity),
    Real.log_pow, Real.log_pow, show δ = t ^ (1 / 4 : ℝ) from rfl, Real.log_rpow ht, hlogt] at hl
  push_cast at hl
  have hx : 0 ≤ x0 k b := (Real.rpow_pos_of_pos two_pos _).le.trans (x0_bounds k b).1
  have hds : dStar k b free.card h - x0 k b ≤ d1 k b :=
    (sub_le_self _ hx).trans (min_le_right _ _)
  unfold quarterLoss
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hds hc.le)
    (Real.log_pos one_lt_two).le]

/-- At every fixed product degree ≥ 2, even `b d₁ ≤ M` eventually. -/
theorem eventually_b_mul_d1 {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ b : ℕ in atTop, (b : ℝ) * d1 k b ≤ (2 : ℝ) ^ b := by
  obtain ⟨N, hN⟩ := ev_pow 1 (1 / 2) (by norm_num)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with b hb hb1
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb1
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  let E := (2 : ℝ) ^ ((1 / 2 : ℝ) * b)
  have he : (b : ℝ) ^ 2 ≤ E := by
    have h := hN b hb
    rw [one_mul] at h
    exact (pow_le_pow_right₀ hb' (show 2 ≤ 3 by decide)).trans h
  have hpow : (2 : ℝ) ^ ((b : ℝ) / k) ≤ E := by
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  calc
    _ ≤ b * ((b : ℝ) * (2 : ℝ) ^ ((b : ℝ) / k)) :=
      mul_le_mul_of_nonneg_left ((d1_le k b).trans (D1_le k b hb1)) (by positivity)
    _ = (b : ℝ) ^ 2 * (2 : ℝ) ^ ((b : ℝ) / k) := by ring
    _ ≤ E * E := mul_le_mul he hpow (by positivity) (by positivity)
    _ = _ := by
      unfold E
      rw [← Real.rpow_add two_pos, ← Real.rpow_natCast]
      congr 1
      ring

theorem quarterLoss_small {k : ℕ} (hk : 2 ≤ k) {c α : ℝ} (hc : 0 < c) :
    (fun b => quarterLoss k b c α) =o[atTop] (fun b : ℕ => (2 : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [eventually_b_mul_d1 hk, eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop ((c * Real.log 2 / 2 + |Real.log α|) / ε))] with b hd hb hεb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hbM : (b : ℝ) ≤ (2 : ℝ) ^ b := by exact_mod_cast (Nat.lt_two_pow_self (n := b)).le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_right _ hb'
  have hlog := Real.log_pos one_lt_two
  have hcoeff := (div_le_iff₀ hε).mp hεb
  unfold quarterLoss
  refine (mul_le_mul_of_nonneg_right (abs_sub _ _) hb'.le).trans ?_
  rw [abs_of_nonneg (show 0 ≤ c * d1 k b * Real.log 2 / 2 by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ c * Real.log 2 / 2 by positivity),
    mul_le_mul_of_nonneg_left hbM (abs_nonneg (Real.log α)),
    mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ 2 ^ b by positivity)]

/-- For arbitrary pin and depth schedules with vanishing bias, the same sublinear
loss works for all circuits and lists at each sufficiently large `b`. -/
theorem quarter_budget_eventually {k : ℕ} (hk : 2 ≤ k) {c α : ℝ} (hc : 0 < c) (hα : 0 < α)
    (a h : ℕ → ℕ) (ht : Tendsto (fun b => tau k b (a b) (h b) c) atTop (nhds 0)) :
    ∃ loss : ℕ → ℝ, loss =o[atTop] (fun b : ℕ => (2 : ℝ) ^ b) ∧
      ∀ᶠ b in atTop, ∀ (B : ℕ) (C : Circuit b B 6) (free : Finset (Fin B × Fin b))
        (pin : Fin B → Word b), free.card = a b → Separated C free pin (h b) (tau k b (a b) (h b) c) →
        ∀ L, α * 2 ^ 2 ^ b ≤ ((univ.filter fun Y => Selects C free pin (h b) L
          (tau k b (a b) (h b) c ^ (1 / 4 : ℝ)) Y).card : ℝ) →
          2 ^ b * Real.log 2 - loss b ≤ Real.log L.card := by
  refine ⟨_, quarterLoss_small (α := α) hk hc, ?_⟩
  filter_upwards [ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 16 by norm_num))] with b hb
  intro B C free pin ha hs L hsel
  rw [← ha] at hb hs hsel
  exact quarter_budget C free pin hc hα hb hs L hsel

#print axioms quarter_budget
#print axioms quarterLoss_small
#print axioms quarter_budget_eventually

end
end SelectiveLookup.Thm6
