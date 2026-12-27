module

public import Thm6_RootExpansion

/-! # Theorem 6: least dimension, real root correction and surplus gap -/

@[expose] public section
namespace SelectiveLookup.Thm6
open Filter

/-- The scale `x₀` indexed by the table exponent `M`, not its logarithm. -/
noncomputable def rootScale (k M : ℕ) : ℝ :=
  ((k.factorial : ℝ) * M) ^ (1 / (k : ℝ))

theorem a₀_eventually_gt {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∀ᶠ M : ℕ in atTop, n < a₀ k M := by
  filter_upwards [eventually_gt_atTop (coeffCount k n)] with M hM
  rwa [← not_le, a₀_le_iff hk, not_le]

/-- For fixed `k ≥ 2` and all sufficiently large `M`, the unique root on
`[k,∞)` has ceiling `a₀` and the claimed `Oₖ(1/x₀)` error. -/
theorem theorem6_large_root {k : ℕ} (hk : 2 ≤ k) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop, 1 ≤ rootScale k M ∧
      ∃ r : ℝ, k ≤ r ∧ realCount k r = M ∧
        (∀ y : ℝ, k ≤ y → realCount k y = M → y = r) ∧
        a₀ k M = ⌈r⌉₊ ∧ |r - (rootScale k M + ((k : ℝ) - 3) / 2)| ≤ C / rootScale k M := by
  obtain ⟨C, hC, hc⟩ := realCount_correction hk
  refine ⟨C, hC, ?_⟩
  have hk' : 0 < k := by omega
  filter_upwards [a₀_eventually_gt hk' k, eventually_ge_atTop 1] with M ha hM
  obtain ⟨r, hl, hu, e, uniq⟩ := realCount_crossing hk' ha
  have hr : (k : ℝ) ≤ r := le_trans (by exact_mod_cast (show k ≤ a₀ k M - 1 by omega)) hl.le
  have hX : 1 ≤ rootScale k M := by
    apply Real.one_le_rpow _ (by positivity)
    exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ k.factorial from Nat.factorial_pos k))
      (by exact_mod_cast hM)
  have hp : 0 < rootScale k M := by linarith
  refine ⟨hX, r, hr, e, uniq, ?_, (le_div_iff₀ hp).mpr (hc r _ hr hp.le ?_)⟩
  · have h : a₀ k M - 1 < ⌈r⌉₊ := by rwa [Nat.lt_ceil]
    exact le_antisymm (by omega) (Nat.ceil_le.mpr hu)
  · rw [rootScale, e, one_div]
    exact Real.rpow_inv_natCast_pow (by positivity) hk'.ne'

/-- Two successive Pascal jumps suffice, even at degree two. -/
private theorem two_jumps {k M : ℕ} (hk : 2 ≤ k) (ha : 3 ≤ a₀ k M) :
    coeffCount k (a₀ k M - 3) + (2 * a₀ k M - 3) < M := by
  have h : coeffCount k (a₀ k M - 1) < M := by
    rw [← not_le, ← a₀_le_iff (by omega : 0 < k)]; omega
  have h₁ := coeffCount_jump hk (a₀ k M - 3)
  have h₂ := coeffCount_jump hk (a₀ k M - 2)
  rw [show a₀ k M - 3 + 1 = a₀ k M - 2 by omega] at h₁
  rw [show a₀ k M - 2 + 1 = a₀ k M - 1 by omega] at h₂
  omega

/-- In the dimension window of the paper the codimension is admissible,
and the gap is in the additive form required by `theorem6_bias_exponent`. -/
theorem theorem6_bias_gap {k : ℕ} (hk : 2 ≤ k) :
    ∀ᶠ M : ℕ in atTop, ∀ z : ℕ, a₀ k M ≤ z → (z : ℝ) ≤ 2 * rootScale k M →
      let s := z - a₀ k M + 3
      s ≤ z ∧ z - s = a₀ k M - 3 ∧ coeffCount k (a₀ k M - 3) + (s + 1) < M := by
  obtain ⟨C, hpos, hc⟩ := theorem6_large_root hk
  filter_upwards [hc, a₀_eventually_gt (show 0 < k by omega) (2 * ⌈C⌉₊ + 10)] with M h ha
  obtain ⟨hX, r, _, _, _, he, hr⟩ := h
  have hu : r ≤ a₀ k M := Nat.ceil_le.mp he.ge
  have hC : |r - (rootScale k M + ((k : ℝ) - 3) / 2)| ≤ ⌈C⌉₊ := by
    exact hr.trans ((div_le_self hpos.le hX).trans (Nat.le_ceil C))
  intro z hz hz'
  have hb : z ≤ 2 * a₀ k M + 2 * ⌈C⌉₊ + 3 := by
    have hk' : (0 : ℝ) ≤ k := by positivity
    exact_mod_cast (show (z : ℝ) ≤ 2 * a₀ k M + 2 * (⌈C⌉₊ : ℝ) + 3 by
      linarith [(abs_le.mp hC).1])
  have := two_jumps hk (show 3 ≤ a₀ k M by omega)
  dsimp only
  omega

#print axioms theorem6_large_root
#print axioms theorem6_bias_gap
end SelectiveLookup.Thm6
