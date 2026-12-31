module
public import GuardMaskTariff

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Generated
open Counted Finset ProjectionGuard ProjectionGuard.GuardPanel ProductPanel Certified.Records

/-- A conditional input, not a mask finder. `init` includes setting up the
state shared by all calls. `lookup` includes selecting a family, reading
the state and row mask, and producing the pin set. -/
structure Producer {F J : Type} {I : F → Type} (L E : ∀ f, I f → J → ℚ) (d : ℕ) (S : Type) where
  init : Counted S
  lookup : S → ∀ f, Finset (I f) → Counted (Finset J)
  works : ∀ f, Supplies (L f) (E f) (lookup init.val f) d

variable {F J : Type} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
  [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ)
  {d : ℕ} {S : Type} (P : Producer L E d S)
  (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)

def generate (pos : ∀ f i, 0 < M f i) : Counted (List (J → Bool)) :=
  let z := Differences.build L E θ β τ M N (fun f => (P.works f).use) μ he pos
  ⟨z.val,P.init.cost + overhead L M (P.lookup P.init.val) z.val.length + z.cost⟩

variable [Nonempty F]

/-- The computed-mask clause of Theorem 7. Setup and each independent-key
call may already cost the full `H^u X^(r 2^d)` allowance. Their costs are
added, never put inside the base of another degree-dependent power. -/
theorem computed (u r : ℕ)
    (setup : P.init.cost ≤ allowance (Fintype.card F) (largest L E θ β τ M U N V μ ε) u r d)
    (calls : ∀ f, ∀ s : IndependentSet (realRows (L f)),
      (P.lookup P.init.val f s.val).cost ≤ allowance (Fintype.card F) (largest L E θ β τ M U N V μ ε) u r d)
    (hb : ∀ f, Valid (L f+E f) (θ f) (M f) (U f)) (ht : ∀ f, Valid (β f) (τ f) (N f) (V f))
    (hw : ∀ i b, 0 ≤ μ i b) (total : ∀ i, ∑ b, μ i b = 1) (h1 : ε ≤ 1) :
    let z := generate L E θ β τ M N P μ he (fun f => (hb f).pos)
    let H := Fintype.card F
    let X := largest L E θ β τ M U N V μ ε
    z.val.length = familyLen K ε ∧ 0 < z.val.length ∧
    (∀ x ∈ z.val, 0 < wordMass (A:=fun _ : J => Bool) μ x) ∧
    z.cost ≤ allowance H X (128+u+650) (128+r+15*familyExponent+2) d ∧
    (∀ f (event : (K f → Bool) → Bool),
      let p := event ∘ GuardList.answer (L f) (E f) (θ f) (β f) (τ f)
      |eventFrequency (A:=fun _ : J => Bool) z.val.get p - eventMass (A:=fun _ : J => Bool) μ p| ≤ ε) ∧
    ∀ (fo : Order F) (f : F) (ko : Order (K f)) (po : Order (K f → Bool)) (event : (K f → Bool) → Bool),
      let p := event ∘ GuardList.answer (L f) (E f) (θ f) (β f) (τ f)
      let a := Query.askFamily L E θ β τ fo f ko z.val (truth ko po event)
      a.val = eventFrequency (A:=fun _ : J => Bool) z.val.get p ∧ a.val ∈ Set.Icc (0:ℚ) 1 ∧
      a.cost ≤ H^650 * X^128 := by
  intro z H X
  unfold H X
  obtain ⟨len,live,supp,acc,fee⟩ := Differences.separate_differences L E θ β τ M U N V
    (fun f => (P.works f).use) μ he hb hw total h1 ht
  refine ⟨len,live,supp,?_,acc,?_⟩
  · obtain ⟨f⟩ := ‹Nonempty F›
    have big : 2 ≤ X := (member_paid L E θ β τ M U N V μ ε f).big
    have paid := overhead_bound L E θ β τ M U N V (P.lookup P.init.val) μ he h1
      (fun g => (hb g).pos) len calls
    exact assemble (H:=Fintype.card F) (X:=largest L E θ β τ M U N V μ ε)
      (e:=650) (a:=15*familyExponent) big Fintype.card_pos setup paid fee
  · intro fo f ko po event p a
    have val : a.val = eventFrequency (A:=fun _ : J => Bool) z.val.get p :=
      Query.ask_value (L f) (E f) (θ f) (β f) (τ f) ko z.val.get po event
    refine ⟨val,?_,Dictionary.read_price L E θ β τ M U N V μ he fo f ko po event z.val len⟩
    rw [val]
    exact eventFrequency_mem live _ _

end ThresholdCounting.Gcost.CertifiedRows.Generated
end
