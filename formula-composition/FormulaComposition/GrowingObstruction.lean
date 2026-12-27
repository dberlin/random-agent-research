module

public import FormulaComposition.GrowingBlocks
import Mathlib.Data.Fin.Embedding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace FormulaComposition.Blocks

open Real Finset
open scoped Classical

private theorem subarray_point {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq B] [Nonempty X] (e : A ↪ B) (z : A → X) :
    prob (fun x : B → X => x ∘ e = z) = 1 / (Fintype.card (A → X) : ℝ) := by
  refine Eq.trans ?_ ((mean_subarray e (fun v => if v = z then (1 : ℝ) else 0)).trans ?_)
  · unfold prob
    congr 1
    funext x
    by_cases h : x ∘ e = z <;> simp [h]
  · simp [expUnif]

private theorem pair_probability {A B : Type} [Fintype A] [Fintype B] (P : A → Prop) (Q : B → Prop) :
    prob (fun p : A × B => P p.1 ∧ Q p.2) = prob P * prob Q := by
  unfold prob
  rw [mean_pair, mul_comm, ← expUnif_mul]
  congr 1
  funext x
  by_cases h : P x <;> simp [h, expUnif]

/-- Pin t tables to zero and pin h on exactly the 2^u possible outputs of the u
remaining tables. A constant formula then works, at a cost of only (t+1)2^u bits. -/
theorem constant_composition_lower (t u : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    (2 : ℝ) ^ (-(((t : ℝ) + 1) * 2 ^ u)) ≤
      prob (fun p : Tables (t + u) (Bits u) × (Bits (t + u) → Bool) => Computes p.1 p.2 L) := by
  let e : Fin t ↪ Fin (t + u) := Fin.castAddEmb u
  let j : Bits u ↪ Bits (t + u) := ⟨Fin.append (fun _ : Fin t => false), by
    intro v w h
    funext i
    simpa using congrFun h (Fin.natAdd t i)⟩
  let P (R : Tables (t + u) (Bits u)) := R ∘ e = fun _ _ => false
  let Q (h : Bits (t + u) → Bool) := h ∘ j = fun _ => false
  have hcost : prob P * prob Q = (2 : ℝ) ^ (-(((t : ℝ) + 1) * 2 ^ u)) := by
    unfold P Q
    rw [subarray_point, subarray_point, rpow_neg (by norm_num)]
    rw [show ((t : ℝ) + 1) * 2 ^ u = ((2 ^ u : ℕ) : ℝ) * t + ((2 ^ u : ℕ) : ℝ) by
      push_cast; ring, rpow_add (by norm_num), rpow_mul_natCast (by norm_num), rpow_natCast]
    simp [Bits, one_div, mul_comm]
  refine le_trans hcost.symm.le ((pair_probability P Q).symm.le.trans (prob_mono ?_))
  rintro ⟨R, h⟩ ⟨hR, hh⟩
  refine ⟨.const false, by simpa [RawFormula.leaves] using hL, fun x => ?_⟩
  let v := fun i => R i (x i)
  have he : (fun i : Fin t => v (Fin.castAdd u i)) = fun _ => false := by
    funext i
    exact congrFun (congrFun hR i) (x (e i))
  have hj : j (fun i => v (Fin.natAdd t i)) = v := by
    change Fin.append (fun _ : Fin t => false) (fun i : Fin u => v (Fin.natAdd t i)) = v
    rw [← he]
    exact Fin.append_castAdd_natAdd
  change false = h v
  exact (congrFun hh _).symm.trans (congrArg h hj)

private theorem quadratic_exp (x : ℝ) (hx : 0 ≤ x) : (x / 2) ^ 2 ≤ exp x := by
  have h : x / 2 ≤ exp (x / 2) := by linarith [add_one_le_exp (x / 2)]
  calc
    _ ≤ (exp (x / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h _
    _ = exp x := by rw [sq, ← exp_add, add_halves]

private theorem face_dominates {θ b : ℝ} (ht : 0 < θ) (hb : 0 < b) {k : ℕ}
    (hk : 16 / (b * (log 2 * θ) ^ 2) ≤ k) : 4 * (k : ℝ) ≤ b * (2 : ℝ) ^ (θ * k) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h := (div_le_iff₀ (by positivity)).mp hk
  rw [rpow_def_of_pos (by norm_num)]
  linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left (quadratic_exp (log 2 * (θ * k)) (by positivity)) hb.le]

private theorem two_losses_lt {x y z : ℝ} (hy : x + 2 ≤ y) (hz : x + 2 ≤ z) :
    (2 : ℝ) ^ (-y) + (2 : ℝ) ^ (-z) < (2 : ℝ) ^ (-x) := by
  refine lt_of_le_of_lt (add_le_add (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hy))
    (rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hz))) ?_
  rw [neg_add, rpow_add (by norm_num), rpow_neg (by norm_num) 2, rpow_two]
  linarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (-x)]

/-- The first base-two rate in a two-term random-outer bound cannot exceed δ, even
for an arbitrarily small nonnegative leaf budget. Here a,b and both thresholds may
all be chosen after δ. Thus a positive a uniform in δ is impossible. -/
theorem random_rate_le_delta {δ a b C : ℝ} (hd : 0 < δ) (hd' : δ < 1) (hb : 0 < b)
    (hC : 0 ≤ C) {k₁ u₁ : ℕ}
    (h : ∀ k ≥ k₁, ∀ u ≥ u₁,
      prob (fun p : Tables k (Bits u) × (Bits k → Bool) => Computes p.1 p.2 (linearBudget C k u)) ≤
        (2 : ℝ) ^ (-a * k * 2 ^ u) + (2 : ℝ) ^ (-b * (2 : ℝ) ^ ((1 - δ) * k))) : a ≤ δ := by
  by_contra! ha
  -- Take u just below (1-δ)k, with a fixed small slack depending on the alleged rate gap.
  let θ := min ((1 - δ) / 2) ((a - δ) / 2)
  have ht : 0 < θ := lt_min (by linarith) (by linarith)
  let g := 1 - δ - θ
  have hg : 0 < g := by unfold g θ; linarith [min_le_left ((1 - δ) / 2) ((a - δ) / 2)]
  have hgap : 0 < a - (1 - g) := by
    unfold g θ
    linarith [min_le_right ((1 - δ) / 2) ((a - δ) / 2)]
  obtain ⟨n, hn⟩ := exists_nat_gt (max (4 / (a - (1 - g)))
    (max (((u₁ : ℝ) + 2) / g) (16 / (b * (log 2 * θ) ^ 2))))
  let k := max k₁ n
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (hn.le.trans (Nat.cast_le.mpr (show n ≤ k from le_max_right _ _)))
  obtain ⟨h₂, h₃⟩ := max_le_iff.mp h₂
  have hx := (div_le_iff₀ hgap).mp h₁
  have hu := (div_le_iff₀ hg).mp h₂
  let u := ⌊g * k⌋₊
  have huf : (u : ℝ) ≤ g * k := Nat.floor_le (by positivity)
  have hfu : g * k < (u : ℝ) + 1 := Nat.lt_floor_add_one _
  have hu₁ : u₁ ≤ u := by exact_mod_cast (show (u₁ : ℝ) ≤ u by linarith)
  have hu₂ : 1 < u := by exact_mod_cast (show (1 : ℝ) < u by linarith [Nat.cast_nonneg (α := ℝ) u₁])
  have huk : u ≤ k := by
    have hg' : g ≤ 1 := by unfold g; linarith
    exact_mod_cast huf.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hg')
  have hl : 0 < logb 2 u := logb_pos (by norm_num) (by exact_mod_cast hu₂)
  have hL : 0 ≤ linearBudget C k u := by unfold linearBudget; positivity
  have hlower : (2 : ℝ) ^ (-((((k - u : ℕ) : ℝ) + 1) * 2 ^ u)) ≤
      prob (fun p : Tables k (Bits u) × (Bits k → Bool) => Computes p.1 p.2 (linearBudget C k u)) := by
    have lower := constant_composition_lower (k - u) u hL
    rw [Nat.sub_add_cancel huk] at lower
    exact lower
  have htotal := hlower.trans (h k (le_max_left _ _) u hu₁)
  rw [neg_mul, neg_mul, neg_mul] at htotal
  apply (not_lt.mpr htotal)
  have hN : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
  have htN : ((((k - u : ℕ) : ℝ) + 1) * 2 ^ u) + 2 ≤ (((k : ℝ) - u) + 3) * 2 ^ u := by
    rw [Nat.cast_sub huk]
    linarith
  apply two_losses_lt
  · exact htN.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
    have he : (θ * k + (u : ℝ)) ≤ (1 - δ) * k := by unfold g at huf; linarith
    calc
      _ ≤ _ := htN
      _ ≤ (4 * (k : ℝ)) * 2 ^ u := mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) u]) (by positivity)
      _ ≤ b * (2 : ℝ) ^ (θ * k) * 2 ^ u := mul_le_mul_of_nonneg_right
        (face_dominates ht hb h₃) (by positivity)
      _ = b * (2 : ℝ) ^ (θ * k + (u : ℝ)) := by rw [rpow_add (by norm_num), rpow_natCast, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le (by norm_num) he) hb.le

end FormulaComposition.Blocks

#print axioms FormulaComposition.Blocks.constant_composition_lower
#print axioms FormulaComposition.Blocks.random_rate_le_delta
