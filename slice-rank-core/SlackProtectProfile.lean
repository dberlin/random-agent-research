module

public import SlackNest
public import JointSupplied

@[expose] public section
noncomputable section
namespace SliceCore.Block.Rectangular.Slack
open Classical Module Submodule JointKernel
variable {I F E J : Type} [Field F] [Field E] {X : I → Type} {s : I} {l : ℕ}

/-- The free multiplier in a row uses `block j` minus the output axis `s`.
The fixed generator uses precisely the complementary set of axes. -/
structure RowSystem (X : I → Type) (E : Type) (s : I) (l : ℕ) where
  block : Fin l → Finset I
  contains : ∀ j, s ∈ block j
  gen : Fin l → (∀ i, X i) → E
  dep : ∀ j x y, (∀ i, i ∉ block j → x i = y i) → gen j x = gen j y

namespace RowSystem
variable (G : RowSystem X E s l)

def space : Submodule E ((∀ i, X i) → E) where
  carrier := {T | ∃ u : Fin l → (∀ i, X i) → E,
    (∀ j x y, (∀ i ∈ (G.block j).erase s, x i = y i) → u j x = u j y) ∧
    T = ∑ j, G.gen j * u j}
  zero_mem' := ⟨fun _ => 0, fun _ _ _ _ => rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    refine ⟨fun j => u j + v j, fun j x y h => congrArg₂ (· + ·) (hu j x y h) (hv j x y h), ?_⟩
    simp only [mul_add, Finset.sum_add_distrib]
  smul_mem' := by
    rintro c _ ⟨u, hu, rfl⟩
    refine ⟨fun j => c • u j, fun j x y h => congrArg (c • ·) (hu j x y h), ?_⟩
    simp only [Finset.smul_sum, mul_smul_comm]

variable [Fintype I]

def singles (p : I) (x₀ : ∀ i, X i) : Submodule E (X p → E) :=
  span E {u | ∃ j, G.block j = Finset.univ.erase p ∧
    u = fun a => G.gen j (Function.update x₀ p a)}

def pairs (p q : I) (x₀ : ∀ i, X i) : Submodule E (X p → X q → E) :=
  span E {u | ∃ j, G.block j = (Finset.univ.erase p).erase q ∧
    u = fun a b => G.gen j (Function.update (Function.update x₀ p a) q b)}

/-- Only the singleton and pair generators matter. The list `g` can be
reindexed; its span is the entire pair space before taking the two quotients.
The same set of allowed axes is used throughout. -/
def Qualifies [∀ i, Fintype (X i)] (e : ℕ) : Prop :=
  ∃ R : Set (Pattern I),
    (∀ j p, G.block j = Finset.univ.erase p → Allowed R p) ∧
    ∀ p q, p ≠ q → s ≠ p → s ≠ q → ∀ x₀ : ∀ i, X i,
      ∃ (P : Module.End E (X p → E)) (Q : Module.End E (X q → E))
        (K : Type) (_ : Fintype K) (g : K → X p → X q → E),
        Fintype.card K ≤ l ∧ span E (Set.range g) = G.pairs p q x₀ ∧
        LinearMap.ker P = G.singles p x₀ ∧ LinearMap.ker Q = G.singles q x₀ ∧
        LinearMap.ker (strip P Q) = cylinders (LinearMap.ker P) (LinearMap.ker Q) ∧
        PairBounds R p q (strip P Q ∘ g) e
end RowSystem

variable [Fintype I] [Fintype J] [∀ i, Fintype (X i)]

/-- One common ground-field kernel for all priced one-dimensional profiles.
No field change of a rank or near-minimality assertion is requested. -/
def ProfileBound (U : J → (∀ i, X i) → F) (s : I) (q e m : ℕ) : Prop :=
  ∃ W : Submodule F (X s → F), finrank F ((X s → F) ⧸ W) ≤ m ∧ ∀ a ∈ W,
    ∀ (E : Type) [Field E] (g : F →+* E) (c : J → E) (l : ℕ), l < q →
    ∀ G : RowSystem X E s l, G.Qualifies e → ∀ H : (∀ i, X i) → E,
      (∀ x v, H (Function.update x s v) = H x) → H ∉ G.space → ∀ y : X s → E,
      (∀ v, (fun x => ∑ j, c j * g (U j (Function.update x s v))) - y v • H ∈ G.space) →
        (fun v => g (a v)) ⬝ᵥ y = 0

#check RowSystem.Qualifies
#check ProfileBound
#print axioms ProfileBound
end SliceCore.Block.Rectangular.Slack
