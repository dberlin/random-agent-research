import IsolationThreshold

namespace Half
open Finset
noncomputable section

/-- Exact worst-pair optimum when one law of masks must serve *every* pair.
    This restriction is not imposed on the pruners in `template_collapse`. -/
def blindOptimum (q : ℕ) : ℝ := (2:ℝ)^q / (2 * ((2:ℝ)^q - 1))

theorem blind_upper {q : ℕ} (hq : 0 < q) {Ω : Type} [Fintype Ω]
    (μ : Law Ω) (mask : Ω → Tag q → Bool) (p : ℝ)
    (good : ∀ x y, x ≠ y → p ≤ μ.av (fun r => cut (mask r x) (mask r y))) :
    p ≤ blindOptimum q := by
  classical
  have h : (1:ℝ) < 2^q := one_lt_pow₀ (by norm_num) hq.ne'
  have bound : (Fintype.card (Tag q) : ℝ) * ((Fintype.card (Tag q) : ℝ) - 1) * p ≤
      (Fintype.card (Tag q) : ℝ)^2 / 2 := by
    calc
      _ = ∑ x : Tag q, ∑ y : Tag q, (p - if x = y then p else 0) := by
        simp [sum_sub_distrib]; ring
      _ ≤ ∑ x : Tag q, ∑ y : Tag q, μ.av (fun r => cut (mask r x) (mask r y)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases e : x = y
        · subst y; simp [cut, Law.const]
        · simpa only [ite_eq_right e, sub_zero] using good x y e
      _ = μ.av (fun r => ∑ x, ∑ y, cut (mask r x) (mask r y)) := by
        simp only [Law.sum_av]
      _ ≤ _ := (μ.mono (fun r => cut_bound (mask r))).trans_eq (μ.const _)
  simp only [Tag, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at bound
  apply (le_div_iff₀ (by linarith : (0:ℝ) < 2 * (2^q - 1))).mpr
  apply le_of_mul_le_mul_left _ (by linarith : (0:ℝ) < 2^q)
  linarith only [bound]

private def flat (q : ℕ) (b : Bool) : HashSeed q 1 := fun _ => (fun _ => false, b)

private theorem flat_cut {q : ℕ} (x y : Tag q) (b : Bool) :
    cut (keep q 1 (flat q b) x) (keep q 1 (flat q b) y) = 0 := by
  simp [keep, flat, parityDot, cut]

/-- Condition one random affine equation on a nonzero linear part. The only
    removed seeds are the two constant functions, neither of which cuts a pair. -/
theorem blind_attained {q : ℕ} (hq : 0 < q) :
    ∃ μ : Law (HashSeed q 1), ∀ x y : Tag q, x ≠ y →
      μ.av (fun r => cut (keep q 1 r x) (keep q 1 r y)) = blindOptimum q := by
  classical
  let M := (2:ℝ)^q
  have h : 1 < M := one_lt_pow₀ (by norm_num) hq.ne'
  let ν := hashLaw q 1
  have distinct : flat q false ≠ flat q true := by
    intro e
    exact Bool.false_ne_true (congrArg (fun r : HashSeed q 1 => (r 0).2) e)
  have weight (r : HashSeed q 1) : M * ν.wt r = 1/2 := by
    have same : ν.wt = fun _ => ν.wt r := by funext s; rfl
    have ht := ν.total
    rw [same, sum_const, card_univ, nsmul_eq_mul] at ht
    simp only [HashSeed, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, pow_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at ht
    dsimp only [M]
    linarith only [ht]
  let w := fun r => (M * ν.wt r - (if r = flat q false then 1/2 else 0) -
    (if r = flat q true then 1/2 else 0)) / (M - 1)
  have nn (r) : 0 ≤ w r := by
    apply div_nonneg _ (sub_nonneg.mpr h.le)
    rw [weight]
    split_ifs with h₀ h₁ h₂
    · exact (distinct (h₀.symm.trans h₁)).elim
    all_goals norm_num
  have avg (f : HashSeed q 1 → ℝ) : (∑ r, w r * f r) =
      (M * ν.av f - 1/2 * f (flat q false) - 1/2 * f (flat q true)) / (M - 1) := by
    have collect (g : HashSeed q 1 → ℝ) : (∑ r, g r / (M - 1)) = (∑ r, g r) / (M - 1) := by
      simp only [div_eq_mul_inv, sum_mul]
    simp only [w, div_mul_eq_mul_div, collect, sub_mul, ite_mul, zero_mul,
      sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, mul_assoc, Law.av, mul_sum]
  have total : ∑ r, w r = 1 := by
    have one := avg (fun _ => 1)
    rw [ν.const] at one
    simp only [mul_one] at one
    rw [one, div_eq_iff (by linarith : M - 1 ≠ 0)]
    ring
  refine ⟨⟨w,nn,total⟩,fun x y hxy => ?_⟩
  change (∑ r, w r * cut (keep q 1 r x) (keep q 1 r y)) = _
  rw [avg, flat_cut, flat_cut, show ν.av (fun r => cut (keep q 1 r x) (keep q 1 r y)) = 1/2 from
    attain_half x y hxy]
  change _ = M / (2 * (M - 1))
  rw [← div_div]
  congr 1
  ring

end
end Half
