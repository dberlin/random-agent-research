module

public import Mathlib

@[expose] public section

open Filter Topology

namespace PachSelection

theorem disk_growth (p : Polynomial ℂ) {r : ℝ} (hr : 0 < r)
    (h : ∀ z : ℂ, ‖z‖ < r → p.eval z ≠ 0) {N : ℕ} (hn : p.natDegree ≤ N) :
    ‖p.eval 1‖ ≤ (1 + 1 / r) ^ N * ‖p.eval 0‖ := by
  have hfactor (z : ℂ) (hz : z ∈ p.roots) : ‖1 - z‖ ≤ (1 + 1 / r) * ‖z‖ := by
    have hz' : r ≤ ‖z‖ := le_of_not_gt fun hlt => h z hlt (Polynomial.isRoot_of_mem_roots hz)
    calc
      ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
      _ ≤ (1 + 1 / r) * ‖z‖ := by
        rw [norm_one, add_mul, one_mul, one_div, inv_mul_eq_div, add_comm (1 : ℝ)]
        exact add_le_add_right ((one_le_div hr).2 hz') _
  have hprod := Multiset.prod_map_le_prod_map₀ (s := p.roots) (fun z => ‖1 - z‖)
    (fun z => (1 + 1 / r) * ‖z‖) (fun _ _ => norm_nonneg _) hfactor
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate] at hprod
  have hpow : (1 + 1 / r) ^ p.roots.card ≤ (1 + 1 / r) ^ N :=
    pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) (p.card_roots'.trans hn)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hpow (norm_nonneg (p.eval 0)))
  simp only [(IsAlgClosed.splits p).eval_eq_prod_roots, norm_mul, Multiset.norm_prod,
    Multiset.map_map, Function.comp_def, zero_sub, norm_neg]
  rw [mul_left_comm ((1 + 1 / r) ^ p.roots.card)]
  exact mul_le_mul_of_nonneg_left hprod (norm_nonneg _)

theorem disk_limit (p : ℝ → Polynomial ℂ) {r : ℝ} (hr : 0 < r) {N : ℕ}
    (hz : ∀ t : ℝ, 0 < t → ∀ z : ℂ, ‖z‖ < r → (p t).eval z ≠ 0)
    (hn : ∀ t, (p t).natDegree ≤ N) {a : ℂ}
    (hzero : Tendsto (fun t => (p t).eval 0) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hone : Tendsto (fun t => (p t).eval 1) (𝓝[>] (0 : ℝ)) (𝓝 a)) : a = 0 := by
  have hle := le_of_tendsto_of_tendsto hone.norm (hzero.norm.const_mul ((1 + 1 / r) ^ N))
    (eventually_mem_nhdsWithin.mono fun t ht => disk_growth (p t) hr (hz t ht) (hn t))
  simpa using hle

end PachSelection
