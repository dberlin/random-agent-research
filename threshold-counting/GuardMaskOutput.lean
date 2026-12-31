module
public import GuardMaskPrice
public import GuardFamilyPrice

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Dictionary
open Counted Finset ProjectionGuard ProjectionGuard.GuardPanel ProductPanel

private lemma scan_growth {H T a e : ℕ} (hh : 1 ≤ H) (ht : 2 ≤ T) (he : 61 ≤ e)
    (h : a ≤ (H*T)^61) : a ≤ H^e * T^128 := by
  rw [mul_pow] at h
  exact h.trans (Nat.mul_le_mul (Nat.pow_le_pow_right hh he)
    (Nat.pow_le_pow_right (by omega) (by decide)))

variable {F J : Type} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
  [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ) (rows : ∀ f, Rows (I f) J)
  {d : ℕ} (pins : ∀ f, ValidPins (L f) (E f) (rows f) d)
  (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε) (pos : ∀ f i, 0 < M f i)

/-- The mask used by every call comes from the input dictionary. The
additional tariff pays all joins on the actual number of emitted words. -/
def publish : Counted (List (J → Bool)) :=
  let z := Differences.build L E θ β τ M N (fun f => masks _ _ _ (pins f)) μ he pos
  ⟨z.val,z.cost + scans L E θ β τ M U N V rows μ ε z.val.length⟩

variable [Nonempty F]

/-- One supported sample for every member and every event, before any
particular event is provided. No row sparsity of `E` is assumed. -/
theorem simultaneous (hb : ∀ f, Valid (L f+E f) (θ f) (M f) (U f))
    (ht : ∀ f, Valid (β f) (τ f) (N f) (V f)) (hw : ∀ i b, 0 ≤ μ i b)
    (total : ∀ i, ∑ b, μ i b = 1) (h1 : ε ≤ 1) :
    let z := publish L E θ β τ M U N V rows pins μ he (fun f => (hb f).pos)
    let T := size L E θ β τ M U N V rows μ ε
    z.val.length = familyLen K ε ∧ 0 < z.val.length ∧
    (∀ x ∈ z.val, 0 < wordMass (A:=fun _ : J => Bool) μ x) ∧
    (∀ f (event : (K f → Bool) → Bool),
      let p := event ∘ GuardList.answer (L f) (E f) (θ f) (β f) (τ f)
      |eventFrequency (A:=fun _ : J => Bool) z.val.get p - eventMass (A:=fun _ : J => Bool) μ p| ≤ ε) ∧
    z.cost ≤ Fintype.card F^650 * T^((15*familyExponent+1)*2^d) := by
  intro z T
  obtain ⟨len,live,supp,acc,cost⟩ := Differences.separate_differences L E θ β τ M U N V
    (fun f => masks _ _ _ (pins f)) μ he hb hw total h1 ht
  refine ⟨len,live,supp,acc,?_⟩
  obtain ⟨f⟩ := ‹Nonempty F›
  have below : largest L E θ β τ M U N V μ ε ≤ T := Nat.le_add_right _ _
  have big := (member_paid L E θ β τ M U N V μ ε f).big.trans below
  have paid := scans_price L E θ β τ M U N V rows μ ε he h1 (fun i => (hb i).pos) len
  exact Query.include_family (H:=Fintype.card F^650) big (by decide : 128 ≤ 15*familyExponent)
    (cost.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left below _)))
    (scan_growth (e:=650) Fintype.card_pos big (by decide) paid)

end ThresholdCounting.Gcost.CertifiedRows.Dictionary
end
