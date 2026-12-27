module
public import SudanRAM
public import SudanRate

@[expose] public section
noncomputable section
open Finset Real Sudan.Binary
open scoped Classical
namespace Sudan

/-- Theorem 1. For any fixed valid sunflower constant, one uniform closed
RAM term computes the family. The guard covers all exceptional sizes.
The term has no truth-table or advice input. -/
theorem theorem_one {C : ℕ} (rob : RobustSunflower C) :
    (∀ N, Monotone (output C (N := N))) ∧
    (∀ N, ∀ x : Input N, ((Machine.run C x).bit = true ↔ fGS C x) ∧
      (Machine.run C x).profile.time ≤ 10000*(N+1)^11) ∧
    (∀ N, ∀ h : 4 ≤ N, ∀ x, (RAM.code C).Safe h x (2*(N+1)) ∧
      ((RAM.code C).run h x = true ↔ fGS C x)) ∧
    0 < factor C ∧ ∀ N ≥ start C,
      exp (rate N / factor C) ≤ sizeFloor (width C N) ∧
      (∀ n (f : Signal (Fin N)) (τ : ℝ), Circuit n f →
        (∀ x, fGS C x ↔ τ ≤ f x) → sizeFloor (width C N) ≤ n) ∧
      (∀ n (f : Signal (Fin N)), BoolCircuit n f →
        (∀ x, fGS C x ↔ 1 ≤ f x) → sizeFloor (width C N) ≤ n) := by
  refine ⟨monotone_output C,Machine.deterministicP C,?_,?_,?_⟩
  · intro N h x
    rw [RAM.semantics]
    exact ⟨RAM.bounded h x C,(Machine.deterministicP C N x).1⟩
  · have := rob.1; unfold factor; positivity
  · intro N hn
    have h := eventually_large rob.1 hn
    exact ⟨h.exp_rate,fun n f τ c e => worst_case rob h ⟨f,c,τ,funext fun x => propext (e x)⟩,
      fun _ _ c e => worst_boolean rob h c e⟩

/-- Theorem 2. Quantification over all randomizations through their observable
threshold predicates. The balanced score is against the true labels, not
against the identity of the chosen component. -/
theorem theorem_two {C : ℕ} (rob : RobustSunflower C) :
    Filter.Tendsto (fun N => tail (order N)) Filter.atTop (nhds 0) ∧
    ∀ N ≥ start C, ∃ h : Active C N,
      (∃ D : Law (Finset (Grid (F N))), ProductLaw (bias (width C N)) D) ∧
      (∀ D : Law (Finset (Grid (F N))), ProductLaw (bias (width C N)) D →
        ∀ s (A : Randomized (Fin N) s),
          (∀ B : ℝ, 16 ≤ B → B ≤ 16*width C N →
            A.avg (positives h) - A.avg (D.map (pad h.1)) ≤
              1/(B-1) + s*(1/B^trunc (width C N) B)) ∧
          (s < sizeFloor (width C N) →
            A.avg (positives h) - A.avg (D.map (pad h.1)) ≤ 1/6 ∧
            (¬∀ x, (fGS C x → 2/3 ≤ A.accept x) ∧ (¬fGS C x → A.accept x ≤ 1/3)) ∧
            A.agreement (fGS C) (positives h) (D.map (pad h.1)) ≤ 1/2+1/12+tail (order N)/2) ∧
          (∀ δ : ℝ, 1/(8*width C N) ≤ δ → δ ≤ 1/2 → s ≤ threshold (width C N) δ →
            A.agreement (fGS C) (positives h) (D.map (pad h.1)) ≤ 1/2+δ)) ∧
      (∀ δ : ℝ, 1/(4*width C N) ≤ δ → δ ≤ 1/2 →
        exp (δ * log (1/δ) * rate N / (2*factor C)) ≤ threshold (width C N) δ) := by
  refine ⟨tail_vanishes rob.1,?_⟩
  intro N hn
  have h := eventually_large rob.1 hn
  refine ⟨h.active,h.bias_exists,?_,fun _ => advantage_rate h⟩
  intro D hy s A
  exact ⟨fun _ lo hi => randomized_gap (h.balanced lo hi) rob h.active hy A,
    randomized rob h hy A,fun _ => small_advantage rob h hy A⟩

end Sudan
