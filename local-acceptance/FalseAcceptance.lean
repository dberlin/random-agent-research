import LocalAsymptotics
import LocalFourth
import SparseVariations

/-! The local perturbation estimate and its polynomial-size consequences.
All constants are chosen before the program or random seed distribution. -/
namespace LocalAcceptance
open Finset Filter
open scoped Classical

/-- At polynomial size, the exceptional fraction among accepted primes is
at most `6k/m` whenever at least a `1/k` fraction of primes is accepted. -/
theorem almost_all {K H D J C : ℕ} (h : Estimates K H D J C) (p k : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ G : Program m, G.deadline ≤ K*m → G.size ≤ m^p →
      (primes m).card ≤ k * (accepted G (primes m)).card →
      m * (exceptions G (m/D) (level m p) H).card ≤ 6*k * (accepted G (primes m)).card ∧
      ∀ x ∈ accepted G (primes m), x ∉ exceptions G (m/D) (level m p) H →
        1 / (m:ℝ)^(4*H*(2*(p+2))) ≤ hit (level m p) H x (errorSet G (m/D)) := by
  filter_upwards [polynomial_local h p, eventually_ge_atTop 32] with m hw hm G ht hs ha
  constructor
  · have he := hw.2 G ht hs
    apply Nat.le_of_mul_le_mul_left _ (show 0 < m by omega)
    calc
      _ = (exceptions G (m/D) (level m p) H).card * m^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (level_lower m p)
      _ ≤ 2^m := he.le
      _ ≤ _ := prime_density m hm
      _ ≤ (6*m) * (k * (accepted G (primes m)).card) := Nat.mul_le_mul (by omega) ha
      _ = _ := by ring
  intro x hx hn
  have hh : threshold (level m p) H ≤ hit (level m p) H x (errorSet G (m/D)) :=
    not_lt.mp fun hlt => hn (mem_filter.mpr ⟨hx,hlt⟩)
  apply le_trans _ hh
  rw [threshold,←one_div]
  exact one_div_le_one_div_of_le (by positivity)
    (by exact_mod_cast cost_bound (show 2 ≤ m by omega) H p)

private theorem estimates (K : ℕ) : ∃ H D J C, Estimates K H D J C := by
  obtain ⟨H,D,J,C,hH,hJ,hD,hC,_,hs⟩ := Sparse.sparse_estimates K
  exact ⟨H,D,J,C,hH,hJ,hD,(eventually_ge_atTop 2).mono fun _ hm => fourth_estimate hm hC,hs⟩

theorem local_bound (K : ℕ) : ∃ H D J : ℕ, 0 < H ∧ 2*H ≤ J ∧ 7 ≤ D ∧
    ∀ᶠ m : ℕ in atTop, ∀ (G : Program m) (L : ℕ), G.deadline ≤ K*m →
      Nat.clog 2 G.size + Nat.clog 2 m ≤ L → J*L ≤ m →
      (exceptions G (m/D) L H).card * 2^L < 2^m ∧
      threshold L H * (((accepted G (primes m)).card : ℝ) - loss m L) ≤ (errorSet G (m/D)).card := by
  obtain ⟨H,D,J,C,h⟩ := estimates K
  exact ⟨H,D,J,h.hH,h.hJ,h.hD,asymptotic_local h⟩

theorem false_acceptance (K p k : ℕ) : ∃ H D : ℕ, 0 < H ∧ 7 ≤ D ∧
    ∀ᶠ m : ℕ in atTop, ∀ G : Program m, G.deadline ≤ K*m → G.size ≤ m^p →
      (primes m).card ≤ k * (accepted G (primes m)).card →
      (2^m ≤ m^(exponent H p + 2) * (errorSet G (m/D)).card ∧
        ∀ y ∈ errorSet G (m/D), Accepts G y ∧ ¬(number y).Prime) ∧
      m * (exceptions G (m/D) (level m p) H).card ≤ 6*k * (accepted G (primes m)).card ∧
      ∀ x ∈ accepted G (primes m), x ∉ exceptions G (m/D) (level m p) H →
        1 / (m:ℝ)^(4*H*(2*(p+2))) ≤ hit (level m p) H x (errorSet G (m/D)) := by
  obtain ⟨H,D,J,C,h⟩ := estimates K
  refine ⟨H,D,h.hH,h.hD,?_⟩
  filter_upwards [deterministic_inverse_polynomial h p k,almost_all h p k] with m he hl G ht hs ha
  exact ⟨he G ht hs ha,hl G ht hs ha⟩

theorem random_seed (K p k : ℕ) : ∃ H D : ℕ, 0 < H ∧ 7 ≤ D ∧
    ∀ᶠ m : ℕ in atTop, ∀ {S : Type} (seeds : Finset S) (w : S → ℝ) (g : S → Program m) (β : ℝ),
      (∀ i ∈ seeds, 0 ≤ w i) → (∑ i ∈ seeds, w i = 1) → 0 ≤ β →
      (∀ i ∈ seeds, (g i).deadline ≤ K*m ∧ (g i).size ≤ m^p) →
      ((primes m).card : ℝ) ≤ k * (∑ i ∈ seeds, w i * (accepted (g i) (primes m)).card) →
      (∀ y ∈ negatives m (m/D), ∑ i ∈ seeds, w i * acceptsIndicator (g i) y ≤ β) →
      1 / (m:ℝ)^(exponent H p) ≤ β := by
  obtain ⟨H,D,J,C,h⟩ := estimates K
  exact ⟨H,D,h.hH,h.hD,randomized_inverse_polynomial h p k⟩

theorem subexponential_size (K k : ℕ) : ∃ D : ℕ, 7 ≤ D ∧ ∀ g : ∀ m, Program m,
    (∀ᶠ m in atTop, (g m).deadline ≤ K*m) →
    (∀ W : ℕ, 0 < W → ∀ᶠ m in atTop, W * Nat.clog 2 (g m).size ≤ m) →
    (∀ᶠ m in atTop, (primes m).card ≤ k * (accepted (g m) (primes m)).card) →
    ∀ A : ℕ, 0 < A → ∀ᶠ m in atTop, 2^(m-m/A) ≤ (errorSet (g m) (m/D)).card := by
  obtain ⟨H,D,J,C,h⟩ := estimates K
  exact ⟨D,h.hD,subexponential_count h k⟩

#print axioms local_bound
#print axioms false_acceptance
#print axioms random_seed
#print axioms subexponential_size
end LocalAcceptance
