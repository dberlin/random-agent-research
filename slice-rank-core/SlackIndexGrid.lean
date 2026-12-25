module

public import JointPrefix
public import SlackQuot
public import SlackWidths

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Module Joint JointKernel

/-- The same allowed set works simultaneously for all pairs of distinct axes
and all realizations of the singleton quotients. -/
def GridPriced {n N t : ℕ} {K : Type} [Field K] (q e : ℕ)
    (G : System (Finset.univ : Finset (Fin n)) (Fin N) K t) : Prop :=
  ∃ R : Set (Fin n), (∀ a, a ∉ R → singleSpan G a = ⊥) ∧
    ∀ a b, a ≠ b → ∀ A D : Module.End K (Fin N → K),
      LinearMap.ker A = singleSpan G a → LinearMap.ker D = singleSpan G b →
      let W := (pairSpan G a b).map (compressPair A D)
      finrank K W ≤ q ∧ (a ∈ R → b ∈ R → HasTests W (Widths.root q e) (Widths.root q e)) ∧
        (a ∈ R → HasTests W 0 (Widths.columns q e))

/-- One subfield-preserving probe on the common numbered grid. Padding
allows both low and high regions to fit inside the alphabet. -/
def GridProbe (n q e b : ℕ) : Prop :=
  ∀ (N : ℕ) [Nonempty (Fin N)], Widths.low q n ≤ N →
    (∀ i : Fin n, Joint.width q (n^n) i.val ≤ N) →
    ∀ (K : Type) [Field K] [Infinite K] (B : Subfield K) [Infinite B]
      (J : Type) [Fintype J] (l : J → ℕ), (∀ j, l j < q) →
    ∀ G : ∀ j, System (Finset.univ : Finset (Fin n)) (Fin N) K (l j),
    (∀ j, GridPriced q e (G j)) → ∀ T : J → Table (Fin n) (Fin N) K,
    (∀ j, T j ∉ (G j).space) →
    ∃ (D : Type) (_ : Fintype D) (P : Table (Fin n) (Fin N) K →ₗ[K] (D → K)),
      Fintype.card D ≤ b ∧ (∀ j, P (T j) ∉ (G j).space.map P) ∧
      ∀ t, (∀ x, t x ∈ B) → ∀ d, P t d ∈ B

#check GridPriced
#print axioms GridPriced
#check GridProbe
#print axioms GridProbe
end SliceCore.Block.Rectangular.Slack
