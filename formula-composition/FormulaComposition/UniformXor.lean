module

public import FormulaComposition.XorTail
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Real

variable {k u : ℕ}

noncomputable def blockScale (k u : ℕ) : ℝ :=
  (2 : ℝ) ^ u / Real.logb 2 (2 * (k : ℝ) * u)

noncomputable def leafBudget (c : ℝ) (k u : ℕ) : ℝ :=
  c * (k : ℝ) ^ 2 * max 1 (blockScale k u)

/-- A single event, simultaneous in all formulas, including those with
internal negations, arbitrary free constants, and repeated variables. -/
def XorHard (γ L : ℝ) (R : Tables k (Bits u)) : Prop :=
  ∀ f : RawFormula (Coord k u), (f.leaves : ℝ) ≤ L →
    let ψ := fun x => f.eval (flatten x)
    let G := xorValue R
    |expUnif (fun x => boolInd (ψ x) * boolSign (G x))| ≤ γ ∧
    expUnif (fun x => boolInd (ψ x == G x)) ≤ 1 / 2 + γ ∧
    ∀ Δ : ℝ, expUnif (fun x => boolInd (ψ x && !(G x))) ≤ Δ →
      expUnif (fun x => boolInd (ψ x)) ≤ γ + 2 * Δ

private theorem xor_hard_of_corr {γ L : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L)
    (R : Tables k (Bits u))
    (hc : ∀ f : Formula (Coord k u), (f.leaves : ℝ) ≤ L →
      |expUnif (fun x => boolInd (f.eval (flatten x)) * boolSign (xorValue R x))| ≤ γ / 2) :
    XorHard γ L R := by
  have hb := hc (.const true) (by simpa [Formula.leaves] using hL)
  simp only [Formula.eval, boolInd, ite_true, one_mul] at hb
  let G := xorValue R
  have iden (b : Bool) : boolSign b = 1 + (-2) * boolInd b := by
    cases b <;> norm_num [boolSign, boolInd]
  have hm : |1 + (-2) * expUnif (fun x => boolInd (G x))| ≤ γ / 2 := by
    rw [← expUnif_mul, ← expUnif_const (X := Fin k → Bits u) 1, ← expUnif_add]
    simpa only [← iden] using hb
  intro f hf
  have h := hc f.toNNF (by rwa [RawFormula.leaves_toNNF])
  simp_rw [RawFormula.eval_toNNF] at h
  let ψ := fun x => f.eval (flatten x)
  change |expUnif (fun x => boolInd (ψ x) * boolSign (G x))| ≤ γ / 2 at h
  refine ⟨h.trans (by linarith), ?_, ?_⟩
  · rw [prob_eq_one_sub_mu_sub_corr ψ G]
    linarith [(abs_le.mp h).1, (abs_le.mp hm).2]
  · intro Δ hΔ
    have eq : expUnif (fun x => boolInd (ψ x)) =
        (-1) * expUnif (fun x => boolInd (ψ x) * boolSign (G x)) +
        2 * expUnif (fun x => boolInd (ψ x && !(G x))) := by
      rw [← expUnif_mul, ← expUnif_mul, ← expUnif_add]
      congr 1; funext x
      rw [neg_one_mul]
      exact boolInd_eq_neg_mul_sign_add_two_err (ψ x) (G x)
    change expUnif (fun x => boolInd (ψ x && !(G x))) ≤ Δ at hΔ
    change expUnif (fun x => boolInd (ψ x)) ≤ _
    linarith [(abs_le.mp h).1]

private theorem log_cost (q : ℝ) (hq : 1 ≤ q) :
    0 < logb 2 (2 * q) ∧ log (16 * q) ≤ 4 * logb 2 (2 * q) := by
  have hq0 : 0 < q := by linarith
  have h2 := log_pos (by norm_num : (1 : ℝ) < 2)
  have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hp := log_pos (show 1 < 2 * q by linarith)
  have hh : log (2 * q) ≤ logb 2 (2 * q) := by
    rw [logb, le_div_iff₀ h2]
    exact mul_le_of_le_one_right hp.le hu
  refine ⟨hp.trans_le hh, ?_⟩
  have h16 : log (16 * q) = 4 * log 2 + log q := by
    rw [log_mul (by norm_num) hq0.ne', show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    norm_num
  rw [log_mul (by norm_num) hq0.ne'] at hh
  linarith [log_nonneg hq]

private theorem forest_cost (hk : 1 ≤ k) (hu : 1 ≤ u) {s d : ℕ} (hs : 1 ≤ s)
    (hs' : (s : ℝ) ≤ blockScale k u) (hd : (d : ℝ) ≤ (k : ℝ) / 256) :
    ((forestCover (Coord k u) s d).card : ℝ) ≤ exp ((k : ℝ) * 2 ^ u / 64) := by
  let q := (k : ℝ) * u
  have hq : 1 ≤ q := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (by exact_mod_cast hu)
  have hq0 : 0 < q := by linarith
  have hα : (Fintype.card (Coord k u) : ℝ) ≤ q := by simp [Coord, q]
  obtain ⟨hp, hl⟩ := log_cost q hq
  rw [blockScale, mul_assoc] at hs'
  have hsb := (le_div_iff₀ hp).mp hs'
  refine (forestCover_card hs q hq hα d).trans ?_
  rw [← exp_log (by positivity : 0 < 16 * q), ← exp_nat_mul, exp_le_exp, Nat.cast_mul]
  calc
    _ ≤ (s : ℝ) * d * (4 * logb 2 (2 * q)) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ = 4 * ((s : ℝ) * logb 2 (2 * q)) * d := by ring
    _ ≤ 4 * (2 : ℝ) ^ u * (k / 256 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsb (by norm_num)) hd (by positivity) (by positivity)
    _ = _ := by ring

private theorem count_and_tail (hk : 1 ≤ k) (hu : 1 ≤ u) (hn : 16 ≤ Fintype.card (Bits u))
    {s : ℕ} (hs : 1 ≤ s) (hs' : (s : ℝ) ≤ blockScale k u) :
    prob (fun R : Tables k (Bits u) => ∃ w ∈ forestCover (Coord k u) s ⌊(k : ℝ) / 256⌋₊,
      exp (-(k : ℝ) / 32) < |expUnif fun x => wordSign w (flatten x) * xorSign R x|) ≤
      exp (-(k : ℝ) * 2 ^ u / 32) := by
  let I := forestCover (Coord k u) s ⌊(k : ℝ) / 256⌋₊
  have hcost := forest_cost hk hu hs hs' (Nat.floor_le (by positivity : 0 ≤ (k : ℝ) / 256))
  refine (prob_union I (fun w R => exp (-(k : ℝ) / 32) <
    |expUnif fun x => wordSign w (flatten x) * xorSign R x|) _
    (fun w _ => xor_tail hn (fun x => wordSign w (flatten x)) (by simp))).trans ?_
  refine (mul_le_mul_of_nonneg_right hcost (exp_pos _).le).trans ?_
  have hcard : (Fintype.card (Bits u) : ℝ) = 2 ^ u := by simp [Bits]
  rw [← exp_add, exp_le_exp, hcard]
  linarith [show (0 : ℝ) ≤ k * 2 ^ u by positivity]

private theorem error_bound {γ : ℝ} (hγ : 0 < γ) (hk : 1024 / γ ≤ k) :
    γ / 4 + exp ((k : ℝ) / 256) * exp (-(k : ℝ) / 64) ≤ γ / 2 := by
  have hh : exp (-(3 * (k : ℝ) / 256)) ≤ γ / 4 := by
    rw [exp_neg, inv_eq_one_div, div_le_iff₀ (exp_pos _)]
    have hh := (div_le_iff₀ hγ).mp hk
    have hl := mul_le_mul_of_nonneg_left (add_one_le_exp (3 * (k : ℝ) / 256)) hγ.le
    linarith
  rw [← exp_add, show (k : ℝ) / 256 + -k / 64 = -(3 * (k : ℝ) / 256) by ring]
  linarith

private theorem uniform_xor_fixed {γ C : ℝ} (hγ : 0 < γ) (hC : 1 ≤ C)
    (ha : ApproxAt (γ / 4) C) (hk : 1 ≤ k) (hu : 4 ≤ u)
    (hkC : C ≤ (k : ℝ) / 256) (hkγ : 1024 / γ ≤ k) :
    prob (fun R : Tables k (Bits u) =>
      ¬ XorHard γ (leafBudget (1 / (6 * 256 ^ 2 * C ^ 2)) k u) R) ≤
      exp (-(k : ℝ) * 2 ^ u / 32) := by
  let c := 1 / (6 * 256 ^ 2 * C ^ 2)
  let D := (k : ℝ) / 256
  have hC0 : 0 < C := by linarith
  have hL : 0 ≤ leafBudget c k u := by
    unfold leafBudget c
    exact mul_nonneg (by positivity) (le_trans zero_le_one (le_max_left _ _))
  have hN : 16 ≤ Fintype.card (Bits u) := by
    simpa [Bits] using (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
  have he := error_bound hγ hkγ
  by_cases h : 1 ≤ blockScale k u
  · let s := ⌊blockScale k u⌋₊
    have hs : 1 ≤ s := Nat.le_floor (by simpa using h)
    have hs' : (s : ℝ) ≤ blockScale k u := Nat.floor_le (by linarith)
    refine le_trans (prob_mono ?_) (count_and_tail hk (by omega) hN hs hs')
    intro R bad
    by_contra good
    apply bad
    apply xor_hard_of_corr hγ hL
    intro f hf
    have hsize : 6 * (f.leaves : ℝ) * C ^ 2 ≤ D ^ 2 * (s + 1 : ℝ) := by
      rw [leafBudget, max_eq_right h] at hf
      calc
        _ ≤ 6 * (c * (k : ℝ) ^ 2 * blockScale k u) * C ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by norm_num)) (sq_nonneg _)
        _ = D ^ 2 * blockScale k u := by unfold c D; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one _).le (sq_nonneg _)
    refine (transfer_cluster ha hC0.le f flatten (xorValue R) hs hkC hsize
      (exp_pos (-(k : ℝ) / 64)).le ?_).trans he
    intro L hl
    obtain ⟨w, hw, ew⟩ := forestCover_complete L (Nat.le_floor hl)
    simp_rw [sign_xorValue, ← ew]
    exact (le_of_not_gt (fun hbad => good ⟨w, hw, hbad⟩)).trans
      (exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  · have ht := envelope_tail (k := k) hN
    have hcard : (Fintype.card (Bits u) : ℝ) = 2 ^ u := by simp [Bits]
    rw [hcard] at ht
    refine le_trans (prob_mono ?_) (ht.trans (exp_le_exp.mpr ?_))
    · intro R bad
      by_contra good
      apply bad
      apply xor_hard_of_corr hγ hL
      intro f hf
      rw [leafBudget, max_eq_left (le_of_not_ge h), mul_one] at hf
      have hsize : C * sqrt f.leaves ≤ D := by
        have hh : (C * sqrt f.leaves) ^ 2 ≤ D ^ 2 := by
          rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
          refine (mul_le_mul_of_nonneg_left hf (sq_nonneg C)).trans ?_
          unfold c D
          field_simp
          nlinarith [sq_nonneg (k : ℝ)]
        nlinarith [show 0 ≤ D from hC0.le.trans hkC]
      exact (transfer_approx ha f flatten (xorValue R) hsize (exp_pos (-(k : ℝ) / 64)).le
        (fun T hT => raw_character_small T R hT (le_of_not_gt good))).trans he
    · linarith [show (0 : ℝ) ≤ k * 2 ^ u by positivity]

/-- Theorem 1. There is no upper cutoff on the number of disjoint blocks.
The bound on the exceptional probability is explicit and uniform in γ. -/
theorem uniform_random_xor (wang : Wang) (γ : ℝ) (hγ : 0 < γ) :
    ∃ c : ℝ, 0 < c ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ u ≥ 4,
      prob (fun R : Tables k (Bits u) => ¬ XorHard γ (leafBudget c k u) R) ≤
        exp (-(k : ℝ) * 2 ^ u / 32) := by
  let δ := min γ 1
  have hd : 0 < δ := lt_min hγ zero_lt_one
  have hd1 : δ ≤ 1 := min_le_right _ _
  have hdγ : δ ≤ γ := min_le_left _ _
  obtain ⟨C, hC, ha⟩ := wang (δ / 4) (by positivity) (by linarith)
  have hC0 : 0 < C := by linarith
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max (256 * C) (1024 / δ))
  refine ⟨1 / (6 * 256 ^ 2 * C ^ 2), by positivity, k₀, fun k hk u hu => ?_⟩
  have ht := hk₀.trans_le (Nat.cast_le.mpr hk)
  have hck := (le_max_left _ _).trans ht.le
  have hdk := (le_max_right _ _).trans ht.le
  have hk1 : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  refine le_trans (prob_mono ?_) (uniform_xor_fixed hd hC ha hk1 hu (by linarith) hdk)
  intro R bad good
  apply bad
  intro f hf
  obtain ⟨h₁, h₂, h₃⟩ := good f hf
  exact ⟨h₁.trans hdγ, h₂.trans (add_le_add le_rfl hdγ),
    fun Δ hΔ => (h₃ Δ hΔ).trans (add_le_add hdγ le_rfl)⟩

end FormulaComposition
