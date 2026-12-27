module

public import FormulaComposition.UniformXor
public import FormulaComposition.WeightedTransfer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

@[expose] public section

namespace FormulaComposition

open Real Finset

variable {k u : ℕ} {Ω : Type} [Fintype Ω]

/-- The amount of entropy and the amount of cancellation need not be the
same. In the periodic case these are k and κk, respectively. -/
noncomputable def compositionScale (k u : ℕ) (q v : ℝ) := q * blockScale k u / v
noncomputable def compositionSize (C v S : ℝ) := v ^ 2 / (6 * 4096 ^ 2 * C ^ 2) * max 1 S

private theorem family_card (hk : 1 ≤ k) (hu : 1 ≤ u) {q v : ℝ} (hv : 0 < v)
    {s d : ℕ} (hs : 1 ≤ s) (hs' : (s : ℝ) ≤ compositionScale k u q v)
    (hd : (d : ℝ) ≤ v / 4096) :
    ((forestCover (Coord k u) s d).card : ℝ) ≤ exp (q * 2 ^ u / 1024) := by
  let n := (k : ℝ) * u
  have hn : 1 ≤ n := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hk) (by exact_mod_cast hu)
  have hn0 : 0 < n := by linarith
  have hα : (Fintype.card (Coord k u) : ℝ) ≤ n := by simp [Coord, n]
  let B := logb 2 (2 * n)
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  have hp := log_pos (show 1 < 2 * n by linarith)
  have hh : log (2 * n) ≤ B := by
    rw [show B = log (2 * n) / log 2 from rfl, le_div_iff₀ h₂]
    exact mul_le_of_le_one_right hp.le (by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have hB := hp.trans_le hh
  have hl : log (16 * n) ≤ 4 * B := by
    rw [log_mul (by norm_num) hn0.ne', show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
    rw [log_mul (by norm_num) hn0.ne'] at hh
    push_cast; linarith [log_nonneg hn]
  rw [compositionScale, blockScale, mul_assoc (2 : ℝ), ← mul_div_assoc, le_div_iff₀ hv] at hs'
  have hsB : (s : ℝ) * (B * v) ≤ q * 2 ^ u := by
    rw [mul_comm B v, ← mul_assoc]
    exact (le_div_iff₀ hB).mp hs'
  refine (forestCover_card hs n hn hα d).trans ?_
  rw [← exp_log (by positivity : 0 < 16 * n), ← exp_nat_mul, exp_le_exp, Nat.cast_mul]
  calc
    _ ≤ (s : ℝ) * d * (4 * B) := mul_le_mul_of_nonneg_left hl (by positivity)
    _ ≤ (s : ℝ) * (v / 4096) * (4 * B) := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity)
    _ = (s : ℝ) * (B * v) / 1024 := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hsB (by norm_num)

/-- Combine a fixed-test tail with a simultaneous small-raw-test event.
The failure bound is uniform over all formulas, including those chosen after
observing the sample. -/
theorem weighted_composition {ε C q v b t γ : ℝ} (ha : ApproxAt ε C) (hε : 0 ≤ ε)
    (hC : 1 ≤ C) (hk : 1 ≤ k) (hu : 1 ≤ u) (hq : 0 ≤ q) (hv : C ≤ v / 4096)
    (hb : 0 ≤ b) (ht : 0 ≤ t) (he : ε + exp (v / 4096) * t ≤ γ)
    (out : Bool → ℝ) (hout : out = boolSign ∨ out = boolInd)
    (g : Ω → (Fin k → Bits u) → ℝ) (hg : ∀ R, expUnif (fun x => |g R x|) ≤ 1)
    (htail : ∀ w : (Fin k → Bits u) → ℝ, (∀ x, |w x| = 1) →
      prob (fun R => t < |overlap w (g R)|) ≤ b * exp (-q * 2 ^ u / 32))
    (hraw : prob (fun R => ∃ T : Finset (Coord k u), (T.card : ℝ) ≤ v / 4096 ∧
      t < |overlap (fun x => ∏ i ∈ T, boolSign (flatten x i)) (g R)|) ≤
      b * exp (-q * 2 ^ u / 32)) :
    prob (fun R => ∃ f : RawFormula (Coord k u),
      (f.leaves : ℝ) ≤ compositionSize C v (compositionScale k u q v) ∧
      γ < |overlap (fun x => out (f.eval (flatten x))) (g R)|) ≤
      b * exp (-q * 2 ^ u / 64) := by
  have hc0 : 0 < C := by linarith
  have hv0 : 0 < v := by linarith
  have hqN : 0 ≤ q * 2 ^ u := by positivity
  let S := compositionScale k u q v
  by_cases h : 1 ≤ S
  · let s := ⌊S⌋₊
    let d := ⌊v / 4096⌋₊
    let I := forestCover (Coord k u) s d
    have hs : 1 ≤ s := Nat.le_floor (by simpa using h)
    have hc := family_card hk hu hv0 hs (Nat.floor_le (by linarith : 0 ≤ S))
      (Nat.floor_le (by positivity : 0 ≤ v / 4096))
    have hbad := prob_union I (fun w R => t < |overlap (fun x => wordSign w (flatten x)) (g R)|)
      _ (fun w _ => htail _ (fun _ => abs_wordSign w _))
    refine le_trans (prob_mono ?_) (hbad.trans ?_)
    · rintro R ⟨f, hf, hfail⟩
      by_contra good
      have hl : 6 * (f.toNNF.leaves : ℝ) * C ^ 2 ≤ (v / 4096) ^ 2 * (s + 1 : ℝ) := by
        rw [RawFormula.leaves_toNNF]
        change (f.leaves : ℝ) ≤ compositionSize C v S at hf
        rw [compositionSize, max_eq_right h] at hf
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
          (by norm_num : (0 : ℝ) ≤ 6)) (sq_nonneg C)).trans ?_
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
          (Nat.lt_floor_add_one S).le (sq_nonneg (v / 4096)))
        field_simp
      apply hfail.not_ge
      have hf' : ∀ x, f.eval x = f.toNNF.eval x := fun x => (RawFormula.eval_toNNF x f).symm
      simp_rw [hf']
      refine (weighted_cluster ha hε hc0.le out hout f.toNNF flatten _ (hg R) hs hv hl ht ?_).trans he
      intro L hlen
      obtain ⟨w, hw, ew⟩ := forestCover_complete L (Nat.le_floor hlen)
      simp_rw [← ew]
      exact le_of_not_gt fun hbad => good ⟨w, hw, hbad⟩
    · refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hb
  · refine le_trans (prob_mono ?_) (hraw.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) hb))
    rintro R ⟨f, hf, hfail⟩
    by_contra good
    have hl : C * sqrt f.toNNF.leaves ≤ v / 4096 := by
      rw [RawFormula.leaves_toNNF]
      change (f.leaves : ℝ) ≤ compositionSize C v S at hf
      rw [compositionSize, max_eq_left (le_of_not_ge h), mul_one] at hf
      have hh : (C * sqrt f.leaves) ^ 2 ≤ (v / 4096) ^ 2 := by
        rw [mul_pow, sq_sqrt (Nat.cast_nonneg _)]
        refine (mul_le_mul_of_nonneg_left hf (sq_nonneg C)).trans ?_
        field_simp; nlinarith [sq_nonneg v]
      nlinarith
    apply hfail.not_ge
    have hf' : ∀ x, f.eval x = f.toNNF.eval x := fun x => (RawFormula.eval_toNNF x f).symm
    simp_rw [hf']
    exact (weighted_transfer ha hε out hout f.toNNF flatten _ (hg R) hl ht
      (fun T hT => le_of_not_gt fun hc => good ⟨T, hT, hc⟩)).trans he

end FormulaComposition
