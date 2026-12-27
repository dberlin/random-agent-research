module

public import Thm12_HubTree
public import Thm12_LowLoad

/-! # Exact, shared descriptions from one low-cost band -/

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.Thm12
open Finset Real
open scoped Classical
noncomputable section
variable {b B : ℕ} (C : Circuit b B 5)

private lemma count_exp (q f n k a o : ℕ) {L : ℝ}
    (ho : (o : ℝ) ≤ exp L * (q + 2 ^ a + 1)) :
    ((2 ^ f * (max 4 q) ^ n * 2 ^ k * o : ℕ) : ℝ) ≤
      exp (f * log 2 + n * log ((max 4 q : ℕ) : ℝ) + k * log 2 +
        (L + (log (q+2) + a * log 2))) := by
  have hq : (0 : ℝ) < ((max 4 q : ℕ) : ℝ) := by exact_mod_cast (show 0 < max 4 q by omega)
  have hu : (q : ℝ) + 2^a + 1 ≤ (q+2) * 2^a := by
    have h : (1 : ℝ) ≤ 2 ^ a := one_le_pow₀ one_le_two
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    exp_add,exp_add,exp_add,exp_add,exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_nat_mul,exp_log two_pos,exp_log hq,exp_log (by positivity)]
  exact mul_le_mul_of_nonneg_left (ho.trans (mul_le_mul_of_nonneg_left hu (by positivity))) (by positivity)

lemma exact_list (hC : C.WF) (q : ℕ) (hq : C.GroupOrderLe q) (lo hi a m : ℕ)
    (D ν : ℝ) (hD : 0 < D)
    (ha : (a : ℝ) + 3 * (medWires C lo hi + (C.outWires 0 : ℝ) / (b : ℝ)^2 +
      (C.outWires 0 : ℝ) / D) ≤ B * (b : ℝ))
    (hprop : (a : ℝ) * D * (1 + lo)^2 ≤ ν * (2 : ℝ)^b)
    (hmed : (medOut C lo hi : ℝ) ≤ ν * 2^b)
    (hhub : 4 * hubTotal C (Hub5 C hi) ≤ m) (hm : m ≤ a) (hd : 1 ≤ D)
    (hconst : log (q+2) ≤ ν * 2^b) :
    ∃ (F : Finset (Fin B × Fin b)) (X : Addr b B)
      (P : Finset (Finset (Addr b B) × (Addr b B → Bool))), F.card = a ∧
      (P.card : ℝ) ≤ exp (C.outputCost + ν * 2^b * (4 + 2 * log ((max 4 q : ℕ) : ℝ))) ∧
      ∀ Y, UpperSelects C F X (m / 4) P (1/2) Y := by
  obtain ⟨pa,hπ,hload,hocc⟩ := light_restriction C lo hi a D hD ha
  let X : Addr b B := fun i j => (pa i j).getD false
  have hX : pa.Agrees X := by intro i j v h; simp [X,h]
  obtain ⟨P,hP,hmem⟩ := CubeBound.cube_count_live C hC q hq pa X hX univ (Hub5 C hi)
  refine ⟨_,X,P,hπ,?_,fun Y => selects_hubs C Y _ _ _ P (hmem Y) _ (by omega)⟩
  have hcount := count_exp q (liveGates C pa univ).card (knownTotal C (liveGates C pa univ) (Hub5 C hi))
    (hubTotal C (Hub5 C hi)) _ _ (CubeBound.outOpts_le C hC q hq (freeBits pa univ) X)
  refine (Nat.cast_le.mpr hP).trans (hcount.trans (exp_le_exp.mpr ?_))
  rw [hπ]
  have h1 : (a : ℝ) * D ≤ ν * (2 : ℝ)^b := (le_mul_of_one_le_right (by positivity)
    (one_le_pow₀ (by simp : (1 : ℝ) ≤ 1 + lo))).trans hprop
  have h2 : (a : ℝ) ≤ ν * (2 : ℝ)^b := (le_mul_of_one_le_right (by positivity) hd).trans h1
  have h3 : ((liveGates C pa univ).card : ℝ) ≤ ν * (2 : ℝ)^b :=
    (Nat.cast_le.mpr (Wires4.card_live_le _ _ _)).trans (hocc.trans h1)
  have h4 : (hubTotal C (Hub5 C hi) : ℝ) ≤ ν * (2 : ℝ)^b := (Nat.cast_le.mpr (by omega :
    hubTotal C (Hub5 C hi) ≤ a)).trans h2
  have h5 : (knownTotal C (liveGates C pa univ) (Hub5 C hi) : ℝ) ≤ 2 * (ν * (2 : ℝ)^b) := by
    have h := (Nat.cast_le (α := ℝ)).mpr (Wires5.knownTotal_le_card C hC lo hi pa univ hload)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] at h
    rw [two_mul]
    exact h.trans (add_le_add ((mul_le_mul_of_nonneg_right hocc (by positivity)).trans hprop) hmed)
  have hl : 0 ≤ log ((max 4 q : ℕ) : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ max 4 q by omega))
  have ht : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h6 (n : ℕ) : (n : ℝ) * log 2 ≤ n := mul_le_of_le_one_right (by positivity) ht
  linarith only [h2,h3,h4,h6 a,h6 (liveGates C pa univ).card,h6 (hubTotal C (Hub5 C hi)),
    hconst,mul_le_mul_of_nonneg_right h5 hl]

end
end SelectiveLookup.Thm12
