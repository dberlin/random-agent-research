module

public import TensorAccuracy
public import TensorBudget

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Finset WeightedRounding Real
open scoped Classical
variable {G : ℕ} {I : Fin G → Type} [∀ g, Fintype (I g)] {d B : ℝ}

theorem output (hd : 0 < d) (w : ∀ g, I g → ℝ)
    (hw : ∀ g i, d*(2:ℝ)⁻¹^(g.val+1) < w g i) (D : Fin G → ℕ)
    (A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ)
    (paid : ∀ g s, Priced (Sigma.uncurry w)
      ((localCharge (precisionFor D) (D g) s.card g:ℝ)*(d*decay g.val))
      (MvPolynomial.rename (Sigma.mk g) (A g s)))
    (c : Choice I → ℝ) (hc : ∀ s, c s ≠ 0 → (∑ g, ∑ i ∈ s g, w g i) ≤ d) :
    wdeg (Sigma.uncurry w) (tensorApply A c) ≤ constantFactor * log (2*envelope D) * d := by
  have hn : 0 ≤ log (2*envelope D) := log_nonneg (by linarith [envelope_one D])
  refine Priced.degree ?_ (by unfold constantFactor; positivity)
  intro m hm
  unfold tensorApply at hm
  obtain ⟨s,_,hs⟩ := mem_biUnion.mp (MvPolynomial.support_sum hm)
  have ne : c s ≠ 0 := by
    intro eq
    simp [eq] at hs
  let n (g) := (s g).card
  have price := cost_bound hd D n (base_cost w hw s (hc s ne))
  have deg := (constant (w := Sigma.uncurry w) (c s)).mul (product univ fun g _ => paid g (s g))
  rw [zero_add] at deg
  exact (deg m hs).trans (price.trans (total_charge hd D))

/-- Precisely the test on a single family of class maps in `filterLower`.
    Both the maps and the price precede the input coefficient array. -/
def Works (d : ℝ) (w : ∀ g, I g → ℝ) (D : Fin G → ℕ) (B : ℝ)
    (A : ∀ g, Finset (I g) → MvPolynomial (I g) ℝ) :=
  ∀ c : Choice I → ℝ,
    (∀ x : ∀ g, I g → ℝ, (∀ g i, |x g i| ≤ 1) → |evalMulti c x| ≤ 1) →
    (∀ s, c s ≠ 0 → (∑ g, ∑ i ∈ s g, w g i) ≤ d) →
    (∀ s, c s ≠ 0 → ∀ g, (s g).card ≤ D g) →
    wdeg (Sigma.uncurry w) (tensorApply A c) ≤ B*d ∧
    ∀ x : ∀ g, I g → ℝ, (∀ g i, IsPlateau (x g i)) →
      |MvPolynomial.eval (Sigma.uncurry x) (tensorApply A c) -
        evalMulti c (fun g i => realSign (x g i))| ≤ 1/32

/-- The matching upper half of Theorem 1‴. Even a cap outside the
    admissible range of the lower bound is allowed here. -/
theorem uniform (hd : 0 < d) (w : ∀ g, I g → ℝ)
    (hw : ∀ g i, d*(2:ℝ)⁻¹^(g.val+1) < w g i ∧ w g i ≤ d*(2:ℝ)⁻¹^g.val)
    (D : Fin G → ℕ) : ∃ A, Works d w D (constantFactor * log (2*envelope D)) A := by
  have hu (g) (i) : w g i ≤ d*decay g.val := by rw [decay,one_div]; exact (hw g i).2
  obtain ⟨A,hA⟩ := operators w hd hu (precisionFor D) D
  refine ⟨A,fun c unit weight limit => ⟨?_,?_⟩⟩
  · exact output hd w (fun g i => (hw g i).1) D A (fun g s => (hA g s).1) c weight
  · exact accuracy _ D A (fun g s => (hA g s).2) c unit limit

end PartialComposition.TensorUpper
