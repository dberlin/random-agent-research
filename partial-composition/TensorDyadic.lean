module

public import TensorScale

@[expose] public section
noncomputable section
namespace PartialComposition.TensorUpper
open Filter Real

def weight (d : ℝ) {G : ℕ} (g : Fin G) (_ : Classes g) := d*(2:ℝ)⁻¹^g.val

/-- The original dyadic test, with no class-cap assumption on its input.
    That condition follows from the actual size of every class. -/
def Dyadic (G : ℕ) (d b : ℝ) (A : ∀ g : Fin G, Finset (Classes g) → MvPolynomial (Classes g) ℝ) :=
  ∀ c : Choice (@Classes G) → ℝ,
    (∀ x : ∀ g : Fin G, Classes g → ℝ, (∀ g i, |x g i| ≤ 1) → |evalMulti c x| ≤ 1) →
    (∀ s, c s ≠ 0 → (∑ g, ((s g).card:ℝ)*(d*(2:ℝ)⁻¹^g.val)) ≤ d) →
    wdeg (Sigma.uncurry (weight d)) (tensorApply A c) ≤ b*d ∧
    ∀ x : ∀ g : Fin G, Classes g → ℝ, (∀ g i, IsPlateau (x g i)) →
      |MvPolynomial.eval (Sigma.uncurry x) (tensorApply A c) -
        evalMulti c (fun g i => realSign (x g i))| ≤ 1/32

lemma dyadic_iff {G : ℕ} {d b : ℝ} {A : ∀ g : Fin G, Finset (Classes g) → MvPolynomial (Classes g) ℝ} :
    Dyadic G d b A ↔ Works d (weight d) caps b A := by
  constructor
  · intro h c unit price _
    apply h c unit
    simpa only [weight,Finset.sum_const,nsmul_eq_mul] using price
  · intro h c unit price
    apply h c unit
    · simpa only [weight,Finset.sum_const,nsmul_eq_mul] using price
    · intro s _ g
      simpa [Classes,caps] using Finset.card_le_univ (s g)

/-- Theorem 1‴, dyadic conclusion: the same coefficient-independent
    maps realize both upper rates. Every successful family, even if
    tested only on the plateaus, must pay both lower rates. -/
theorem dyadic : ∃ C : ℝ, 0 < C ∧ ∀ᶠ G : ℕ in atTop, ∀ d : ℝ, 0 < d →
    (∃ b A, Dyadic G d b A ∧ b ≤ C*log (2+(G:ℝ)) ∧ b ≤ C*log (log (4+population G))) ∧
    (∀ b A, Dyadic G d b A → log (2+(G:ℝ))/4 ≤ b ∧ log (log (4+population G))/4 ≤ b) := by
  have nn : 0 ≤ constantFactor := by unfold constantFactor; positivity
  refine ⟨2*constantFactor+1,by positivity,?_⟩
  filter_upwards [compare] with G large
  intro d hd
  have price (g : Fin G) (i : Classes g) : d*(2:ℝ)⁻¹^(g.val+1) < weight d g i ∧
      weight d g i ≤ d*(2:ℝ)⁻¹^g.val := by
    refine ⟨?_,le_rfl⟩
    rw [weight,pow_succ]
    have p : 0 < d*(2:ℝ)⁻¹^g.val := by positivity
    linarith only [p]
  have fit (g : Fin G) : caps g ≤ Fintype.card (Classes g) ∧ caps g ≤ 2^(g.val+1) :=
    ⟨by simp [caps,Classes],Nat.pow_le_pow_right (by decide) (Nat.le_succ _)⟩
  obtain ⟨l,a,b,c⟩ := large
  obtain ⟨⟨A,h⟩,lo⟩ := matching hd (weight d) price caps fit l
  refine ⟨⟨_,A,dyadic_iff.mpr h,?_,?_⟩,fun B U ok => ?_⟩
  · linarith only [l,c,a,mul_le_mul_of_nonneg_left c nn,mul_le_mul_of_nonneg_left a nn]
  · linarith only [l,c,mul_le_mul_of_nonneg_left c nn]
  · have low := lo B U (dyadic_iff.mp ok)
    constructor <;> linarith only [low,a,b]

end PartialComposition.TensorUpper
