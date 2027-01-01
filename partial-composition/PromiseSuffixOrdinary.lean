module

public import PromiseSuffixPolynomial

@[expose] public section
noncomputable section
namespace PartialComposition.Suffix
open Finset Real
open scoped Classical
variable {ι α : Type} [Fintype ι] {S : Finset α} {n : α → ι → ℕ} {d : ℕ} {v : ι → ℝ}

lemma ordinary_test (c : α → ℝ) (large : ∀ i, 1 ≤ v i) (cost : ∀ j ∈ S, ∑ i, n j i ≤ d) :
    ∃ F, AnalyticTest (monomialRule S n) (fun t => evaluate S c n (fun i => sin (rate (v i)*t i)))
      ((d:ℝ)*(π/2)) F := by
  let F := fun z : ι → ℂ => ∑ j ∈ S, (c j:ℂ) * ∏ i, Complex.sin (rate (v i)*z i) ^ n j i
  refine ⟨F,?_,?_,?_,?_⟩
  · intro x
    simp [F,evaluate]
  · intro a X hx
    unfold F
    fun_prop
  · intro a k A X rule hx zero
    let f := fun i w => Complex.sin (rate (v i)*X i w)
    have analytic (i) : AnalyticAt ℂ (f i) a := by unfold f; fun_prop
    have kill (i) (hi : i ∈ A) : f i a = 0 := by simp [f,zero i hi]
    unfold F
    apply order_sum
    intro j hj
    have all := powers_order univ A (n j) f analytic kill
    rw [univ_inter] at all
    have lower : (k:ℕ∞) ≤ (↑(∑ i ∈ A, n j i):ℕ∞) := by exact_mod_cast rule j hj
    have a1 : AnalyticAt ℂ (fun _ : ℂ => (c j:ℂ)) a := analyticAt_const
    have a2 : AnalyticAt ℂ (fun w => ∏ i, f i w ^ n j i) a := by fun_prop
    change (k:ℕ∞) ≤ analyticOrderAt (fun w => (c j:ℂ) * ∏ i, f i w ^ n j i) a
    rw [analyticOrderAt_fun_mul a1 a2]
    exact (lower.trans all).trans le_add_self
  refine ⟨∑ j ∈ S, ‖(c j:ℂ)‖,sum_nonneg (fun _ _ => norm_nonneg _),?_⟩
  intro z M hm hz
  unfold F
  rw [sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro j hj
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (monomial_bound hm large z hz (cost j hj)) (norm_nonneg _)

/-- Ordinary polynomial analogue, under an arbitrary family of dyadic
thresholds. Every exponent counts, including repeated powers at one site. -/
theorem ordinary_cumulative (c : α → ℝ) (large : ∀ i, 1 ≤ v i)
    (cost : ∀ j ∈ S, ∑ i, n j i ≤ d)
    (unit : ∀ y, (∀ i, |y i| ≤ 1) → |evaluate S c n y| ≤ 1)
    (high : 3/8 ≤ |evaluate S c n (fun i => (v i)⁻¹)|)
    (G : Finset ℕ) (k : ℕ → ℕ)
    (support : ∀ j ∈ G, ∀ a ∈ S, k j ≤ ∑ i with dyad j ≤ v i, n a i) :
    ∑ j ∈ G, dyad j * k j ≤ 120000 * ((d:ℝ)*(π/2)) * sqrt G.card := by
  have vp (i) : 0 < v i := lt_of_lt_of_le zero_lt_one (large i)
  have choose_sign : ∃ a : α → ℝ, (∀ y, (∀ i, |y i| ≤ 1) → |evaluate S a n y| ≤ 1) ∧
      3/8 ≤ evaluate S a n (fun i => (v i)⁻¹) := by
    rcases le_or_gt 0 (evaluate S c n (fun i => (v i)⁻¹)) with hp|hn
    · rw [abs_of_nonneg hp] at high; exact ⟨c,unit,high⟩
    rw [abs_of_neg hn] at high
    have neg (x : ι → ℝ) : evaluate S (fun j => -c j) n x = -evaluate S c n x := by
      simp only [evaluate,neg_mul,sum_neg_distrib]
    exact ⟨fun j => -c j,fun y hy => by rw [neg,abs_neg]; exact unit y hy,by rwa [neg]⟩
  obtain ⟨a,cap,hit⟩ := choose_sign
  obtain ⟨F,cert⟩ := ordinary_test a large cost
  refine dyadic_budget cert (fun x => cap _ (fun i => abs_sin_le_one _)) (by positivity) ?_ vp G support
  have endpoint (i) : sin (rate (v i)*(v i)⁻¹) = (v i)⁻¹ := rate_endpoint (large i)
  simpa only [endpoint] using hit

end PartialComposition.Suffix
