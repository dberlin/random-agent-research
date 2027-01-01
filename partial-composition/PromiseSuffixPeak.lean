module

public import PromiseSuffixAmplify

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Real
open scoped Classical

/-- A fixed positive peak is enough. The multiplicative constant is
chosen before all arities, prices, degree and suffix thresholds. -/
theorem fixed_peak {τ : ℝ} (pos : 0 < τ) : ∃ C : ℝ, 0 < C ∧
    ∀ {ι α : Type} [Fintype ι] {v : ι → ℝ} {S : Finset α} {n : α → ι → ℕ} {d : ℕ}
      (c : α → ℝ), (∀ i, 1 ≤ v i) → (∀ j ∈ S, ∑ i, n j i ≤ d) →
      (∀ y, (∀ i, |y i| ≤ 1) → |evaluate S c n y| ≤ 1) →
      τ ≤ |evaluate S c n (fun i => (v i)⁻¹)| →
      ∀ (G : Finset ℕ) (k : ℕ → ℕ),
      (∀ j ∈ G, ∀ a ∈ S, k j ≤ ∑ i with dyad j ≤ v i, n a i) →
      ∑ j ∈ G, dyad j * k j ≤ C * d * sqrt G.card := by
  obtain ⟨t,boost⟩ := reach_peak pos
  refine ⟨120000*3^t*(π/2),by positivity,?_⟩
  intro ι α fin v S n d c large cost unit high G k support
  have vp (i) : 0 < v i := zero_lt_one.trans_le (large i)
  have choose_sign : ∃ a : α → ℝ, (∀ y, (∀ i, |y i| ≤ 1) → |evaluate S a n y| ≤ 1) ∧
      τ ≤ evaluate S a n (fun i => (v i)⁻¹) := by
    rcases le_or_gt 0 (evaluate S c n (fun i => (v i)⁻¹)) with hp|hn
    · rw [abs_of_nonneg hp] at high; exact ⟨c,unit,high⟩
    rw [abs_of_neg hn] at high
    have neg (x : ι → ℝ) : evaluate S (fun j => -c j) n x = -evaluate S c n x := by
      simp only [evaluate,neg_mul,sum_neg_distrib]
    exact ⟨fun j => -c j,fun y hy => by rw [neg,abs_neg]; exact unit y hy,by rwa [neg]⟩
  obtain ⟨a,cap,hit⟩ := choose_sign
  obtain ⟨F,cert⟩ := ordinary_test a large cost
  obtain ⟨H,good⟩ := cert.iterate (by positivity) t
  have u : evaluate S a n (fun i => (v i)⁻¹) ≤ 1 := by
    apply (le_abs_self _).trans
    apply cap
    intro i
    rw [abs_of_pos (inv_pos.mpr (vp i))]
    exact inv_le_one_of_one_le₀ (large i)
  have endpoint (i) : sin (rate (v i)*(v i)⁻¹) = (v i)⁻¹ := rate_endpoint (large i)
  have peak : 3/8 ≤ Round.iter t (evaluate S a n (fun i => sin (rate (v i)*(v i)⁻¹))) := by
    simpa only [endpoint] using boost _ hit u
  refine (dyadic_budget good (fun x => Round.preserves (cap _ (fun i => abs_sin_le_one _)) t)
    (by positivity) peak vp G support).trans_eq ?_
  ring

end PartialComposition.Suffix
