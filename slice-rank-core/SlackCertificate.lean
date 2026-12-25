module

public import SlackOrientation
public import SlackMeter
public import SlackIndexGrid
public import SlackEndVolume

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Joint JointKernel Module Finset

def AllMeters (n m q e : ℕ) (hnm : n = m + 2) : Prop :=
  ∀ (N : ℕ) [Nonempty (Fin N)], Widths.low q n ≤ N →
    ∀ (wide : ∀ i : Fin n, width q (n^n) i.val ≤ N)
    (K : Type) [Field K] [Infinite K] (B : Subfield K) [Infinite B]
    (J : Type) [Fintype J] (t : J → ℕ) (G : ∀ j, System (univ : Finset (Fin n)) (Fin N) K (t j)),
    (∀ j, t j ≤ q) → (∀ j i, ((G j).D i).card + 2 ≤ n) →
    ∀ (allowed : J → Set (Fin n)),
    (∀ j p r, p ≠ r → let W := pairSpan (G j) p r
                      finrank K W ≤ q ∧
                      (p ∈ allowed j → r ∈ allowed j → HasTests W (Widths.root q e) (Widths.root q e)) ∧
                      (p ∈ allowed j → HasTests W 0 (Widths.columns q e))) →
    ∀ (R : Scan N K (Fin q)) (L : J → Fin n → (Fin q → K) →ₗ[K] (Fin N → K))
      (U : J → Module.End K (Table (Fin n) (Fin N) K)),
    (∀ v, (∀ i, v i ∈ B) → ∀ i, R v i ∈ B) →
    (∀ j i, i ∉ allowed j → L j i = 0) →
    (∀ j u, U j (pureTable u) = pureTable (fun i => u i - L j i (R (u i)))) →
    ∀ (x : Parameters n N → K), (∀ p, x p ∈ B) →
    ∀ (a : (Bool ⊕ Fin m) ≃ Fin n) (σ : Equiv.Perm (Fin n)),
    (∀ i, (σ (a (.inr i))).val = i.val+2) →
    ∃ P : Table (Fin n) (Fin N) K →ₗ[K] (Meter q n m e → K),
      (∀ T, (∀ z, T z ∈ B) → ∀ d, P T d ∈ B) ∧
      ∀ j, (a (.inl true) ∈ allowed j → a (.inl false) ∈ allowed j) →
        ∀ T, U j T ∈ (G j).space → P T = 0 → Oriented hnm wide (G j) x (U j T) a

#check AllMeters
#print axioms AllMeters
end SliceCore.Block.Rectangular.Slack
