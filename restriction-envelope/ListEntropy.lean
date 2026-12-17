import BooleanEntropy
import ProjectionBound
import Mathlib.Tactic.FieldSimp

namespace RestrictionEnvelope
open Finset Real
noncomputable section
variable {Ω ι J : Type} [Fintype Ω] [Fintype ι] [DecidableEq ι] [Fintype J] [LinearOrder J]

/-- For any input law, the label entropy exceeds twice the logarithm of
    the square-root mass by at most the entropy deficit of the input.
    No uniformity or independence of the coordinates of X is required. -/
theorem first_hit_entropy (name : Word ι → J) (S : J → Finset ι) (b : J → Word ι) {w : ℕ}
    (width : ∀ j, (S j).card ≤ w)
    (hit : ∀ x, ∀ k ∈ S (name x), x k = b (name x) k)
    (first : ∀ x j, (∀ k ∈ S j, x k = b j k) → name x ≤ j)
    (p : Ω → ℝ) (X : Ω → Word ι) (hp : ∀ ω, 0 ≤ p ω) (hs : ∑ ω, p ω = 1) :
    entropy p (fun ω => name (X ω)) ≤
      (Fintype.card ι : ℝ) - entropy p X + 2*w*(log 3 / log 2) := by
  let n : ℝ := Fintype.card (Word ι)
  let c : ℝ := 3^w * n
  let r (j : J) : ℝ := hitCount name j
  let q (j : J) := Real.sqrt (r j * n) / c
  let v (x : Word ι) := q (name x) / r (name x)
  have hn : 0 < n := by unfold n; positivity
  have hc : 0 < c := by unfold c; positivity
  have hr (x : Word ι) : 0 < r (name x) := by
    unfold r hitCount
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x,by simp⟩)
  have hq (j : J) : 0 ≤ q j := div_nonneg (sqrt_nonneg _) hc.le
  have qpos (x : Word ι) : 0 < q (name x) := div_pos (sqrt_pos.mpr (mul_pos (hr x) hn)) hc
  have vpos (x : Word ι) : 0 < v x := div_pos (qpos x) (hr x)
  have qsum : ∑ j, q j ≤ 1 := by
    unfold q
    simp_rw [div_eq_mul_inv]
    rw [← sum_mul, ← div_eq_mul_inv, div_le_iff₀ hc, one_mul]
    exact first_hit_sqrt name S b width hit first
  have vsum : ∑ x, v x ≤ 1 := by
    rw [← sum_fiberwise_of_maps_to (t := univ) (g := name) (fun _ _ => mem_univ _) v]
    apply le_trans _ qsum
    apply sum_le_sum
    intro j _
    calc
      _ = ∑ _x ∈ univ.filter (fun x => name x = j), q j / r j :=
        sum_congr rfl fun x hx => by simp only [v, (mem_filter.mp hx).2]
      _ = r j * (q j / r j) := by rw [sum_const, nsmul_eq_mul]; rfl
      _ ≤ q j := by
        by_cases zero : r j = 0
        · simpa [zero] using hq j
        · rw [mul_div_cancel₀ _ zero]
  have lc : log n = Fintype.card ι * log 2 := by
    have e : Fintype.card (Word ι) = 2^(Fintype.card ι) := by simp [Word]
    unfold n
    rw [e, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  have code (x : Word ι) : -log (q (name x)) + -log (v x) =
      Fintype.card ι * log 2 + 2 * w * log 3 := by
    have key : q (name x) * v x = n / c^2 := by
      unfold v q
      rw [← mul_div_assoc, ← sq, div_pow, Real.sq_sqrt (mul_pos (hr x) hn).le]
      field_simp [(hr x).ne']
    rw [← neg_add, ← log_mul (qpos x).ne' (vpos x).ne', key,
      log_div hn.ne' (pow_ne_zero 2 hc.ne'), log_pow, show c = 3^w*n from rfl,
      log_mul (by positivity) hn.ne', log_pow, lc]
    push_cast
    ring
  have sum := add_le_add
    (entropy_le_code p (fun ω => name (X ω)) hp q hq qsum (fun ω => qpos (X ω)))
    (entropy_le_code p X hp v (fun x => (vpos x).le) vsum (fun ω => vpos (X ω)))
  rw [← add_div, ← sum_add_distrib] at sum
  simp_rw [← mul_add, code, ← sum_mul, hs, one_mul] at sum
  rw [add_div, mul_div_cancel_right₀ _ (log_pos (by norm_num : (1:ℝ)<2)).ne',
    mul_div_assoc] at sum
  linarith

#print axioms first_hit_entropy
end
end RestrictionEnvelope
