module

public import Unrestricted

@[expose] public section

namespace AdaptiveSearch

open Finset Filter

private theorem geom_load (p : ℝ) (n : ℕ) :
    ∑ a ∈ range n, p * (1 - p) ^ a = 1 - (1 - p) ^ n := by
  rw [← Finset.mul_sum, mul_comm]
  have h := geom_sum_mul_neg (1 - p) n
  rwa [sub_sub_cancel] at h

/-- Exact coefficient at arbitrary depth when each stochastic coordinate's load is
constant on the support. In the serial simulation give every first requester weight
`p_j`. The quadratic factor is `p_j (1-(1-p_j)^n)`, and the missing fraction tends
to zero at every positive load. No condition is needed off support. -/
theorem unrestricted_constant {σ ι A O : Type*} [Fintype σ] [Fintype ι] [DecidableEq ι]
    [LinearOrder ι] [Fintype A] [DecidableEq A] {d : ℕ} {μ : (ι → A) → ℝ} {P : ι → A → ℝ}
    (𝒜 : RandAlg σ ι A O d) (hP : ∀ j, IsLaw (P j)) (hμ : IsLaw μ)
    (hac : AbsCont μ (prodLaw P)) {b : ℝ} (hb0 : 0 ≤ b)
    (hb : ∀ x, 0 < μ x → ∀ j, Stochastic P j → 𝒜.load j x ≤ b)
    (hc : ∀ j, Stochastic P j → ∀ x, 0 < μ x → ∀ y, 0 < μ y → 𝒜.load j x = 𝒜.load j y) :
    𝒜.transcriptDiv μ (prodLaw P) ≤ b * klDiv μ (prodLaw P) := by
  classical
  obtain ⟨y, -, hy⟩ := (sum_pos_iff_of_nonneg (fun x _ => hμ.1 x)).mp
    (show 0 < ∑ x, μ x by rw [hμ.2]; exact one_pos)
  let p := fun j => if Stochastic P j then 𝒜.load j y else 0
  have hp : ∀ j, Stochastic P j → ∀ x, 0 < μ x → p j = 𝒜.load j x := by
    intro j hj x hx
    exact (ite_eq_left hj).trans (hc j hj y hy x hx)
  have hA : ∀ n : ℕ, ∀ x, 0 < μ x → ∀ j,
      ∑ a ∈ range n, p j ^ 2 * (1 - 𝒜.load j x) ^ a ≤ b := by
    intro n x hx j
    by_cases hj : Stochastic P j
    · rw [hp j hj x hx]
      simp only [sq, mul_assoc, ← Finset.mul_sum]
      have e := geom_load (𝒜.load j x) n
      rw [← Finset.mul_sum] at e
      rw [e]
      exact (mul_le_of_le_one_right (load_nonneg' 𝒜 j x)
        (sub_le_self _ (pow_nonneg (sub_nonneg.mpr (load_le_one' 𝒜 j x)) n))).trans (hb x hx j hj)
    · simpa [p, hj] using hb0
  have hlim : Real.sqrt (𝒜.transcriptDiv μ (prodLaw P)) ≤
      Real.sqrt (b * klDiv μ (prodLaw P)) + 0 * Real.sqrt (b * Dstar μ P) := by
    apply le_of_forall_pos_cont (f := fun ε => Real.sqrt (b * klDiv μ (prodLaw P)) +
      ε * Real.sqrt (b * Dstar μ P)) (by fun_prop)
    intro ε hε
    have he : ∀ᶠ n : ℕ in atTop, ∀ j, 0 < p j → (1 - p j) ^ n ≤ ε := by
      refine eventually_all.mpr fun j => ?_
      by_cases hj : 0 < p j
      · have hle : p j ≤ 1 := by
          unfold p
          split_ifs
          · exact load_le_one' 𝒜 j y
          · exact zero_le_one
        have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hle)
          (sub_lt_self 1 hj)
        exact (ht.eventually (gt_mem_nhds hε)).mono fun _ h _ => h.le
      · exact Eventually.of_forall fun _ h => (hj h).elim
    obtain ⟨n, hn⟩ := he.exists
    refine serial_core_weighted 𝒜 hP hμ hac n (fun j _ => p j) (hA n) hε.le hb0 ?_ hb
    intro x hx j hj hpos
    rw [← hp j hj x hx] at hpos ⊢
    have hle : p j ≤ 1 := (hp j hj x hx).trans_le (load_le_one' 𝒜 j x)
    rw [geom_load, sub_sub_cancel, abs_of_nonneg (pow_nonneg (sub_nonneg.mpr hle) n)]
    exact hn j hpos
  rw [zero_mul, add_zero] at hlim
  have hD := klDiv_nonneg hμ (isLaw_prodLaw hP) hac
  exact (le_sq_sqrt _).trans ((pow_le_pow_left₀ (Real.sqrt_nonneg _) hlim 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hb0 hD)))

end AdaptiveSearch
