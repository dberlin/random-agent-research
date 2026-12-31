module
public import GuardMaskOutput
public import GuardReadBudget
public import GuardFamilyResponse
import all GuardFamilyPrice

@[expose] public section
noncomputable section
namespace ThresholdCounting.Gcost.CertifiedRows.Dictionary
open Counted Finset ProjectionGuard ProjectionGuard.GuardPanel ProductPanel Certified.Records

variable {F J : Type} [Fintype F] [DecidableEq F] [Fintype J] [DecidableEq J]
  {I K : F → Type} [∀ f, Fintype (I f)] [∀ f, Fintype (K f)]
  [∀ f, DecidableEq (I f)] [∀ f, DecidableEq (K f)]
  (L E : ∀ f, I f → J → ℚ) (θ : ∀ f, I f → ℚ) (β : ∀ f, K f → I f → ℚ) (τ : ∀ f, K f → ℚ)
  (M U : ∀ f, I f → ℕ) (N V : ∀ f, K f → ℕ)
  (μ : J → Bool → ℚ) {ε : ℚ} (he : 0 < ε)

include he in
omit [DecidableEq F] in
/-- A later literal event reads neither the pins nor the certificates.
Its own cost bound needs no sparsity promise or sampling oracle. -/
theorem read_price (fo : Order F) (f : F) (ko : Order (K f)) (po : Order (K f → Bool))
    (event : (K f → Bool) → Bool) (xs : List (J → Bool)) (len : xs.length = familyLen K ε) :
    (Query.askFamily L E θ β τ fo f ko xs (truth ko po event)).cost ≤
      Fintype.card F^650 * largest L E θ β τ M U N V μ ε ^ 128 := by
  classical
  let instanceF : Nonempty F := ⟨f⟩
  have b := member_paid L E θ β τ M U N V μ ε f
  have keys : (truth ko po event).length ≤ largest L E θ β τ M U N V μ ε := by
    rw [truth,List.length_map,po.length,Fintype.card_fun,Fintype.card_bool]
    have n : 2^Fintype.card (K f) ≤ certifiedStar (L f) (U f) (V f) := outputs_le_star ..
    exact n.trans ((Nat.le_add_left _ _).trans ((Nat.le_add_right _ _).trans
      (member L E θ β τ M U N V μ ε f)))
  have amt := len.le.trans (rounds_bound L E θ β τ M U N V μ he)
  rw [Query.askFamily,bind_cost,tick_cost,fo.length]
  exact (Nat.add_le_add_left (b.read_cost ko xs.get (truth ko po event)) _).trans
    (Query.family_tariff b.big Fintype.card_pos amt (ko.length.le.trans b.tests) keys le_rfl)

variable [Nonempty F] (rows : ∀ f, Rows (I f) J) {d : ℕ}
  (pins : ∀ f, ValidPins (L f) (E f) (rows f) d)

/-- The same tape and all repetitions are used for each subsequent event.
The first price after accuracy is for the query alone. -/
theorem response (hb : ∀ f, Valid (L f+E f) (θ f) (M f) (U f))
    (ht : ∀ f, Valid (β f) (τ f) (N f) (V f)) (hw : ∀ i b, 0 ≤ μ i b)
    (total : ∀ i, ∑ b, μ i b = 1) (h1 : ε ≤ 1) :
    let z := publish L E θ β τ M U N V rows pins μ he (fun f => (hb f).pos)
    let T := size L E θ β τ M U N V rows μ ε
    ∀ (fo : Order F) (f : F) (ko : Order (K f)) (po : Order (K f → Bool)) (event : (K f → Bool) → Bool),
      let p := event ∘ GuardList.answer (L f) (E f) (θ f) (β f) (τ f)
      let a := Query.askFamily L E θ β τ fo f ko z.val (truth ko po event)
      a.val = eventFrequency (A:=fun _ : J => Bool) z.val.get p ∧ a.val ∈ Set.Icc (0:ℚ) 1 ∧
      |a.val - eventMass (A:=fun _ : J => Bool) μ p| ≤ ε ∧
      a.cost ≤ Fintype.card F^650 * largest L E θ β τ M U N V μ ε ^ 128 ∧
      z.cost + a.cost ≤ Fintype.card F^650 * T^((15*familyExponent+1+1)*2^d) := by
  intro z T fo f ko po event p a
  obtain ⟨len,live,_,acc,fee⟩ := simultaneous L E θ β τ M U N V rows pins μ he hb ht hw total h1
  have val : a.val = eventFrequency (A:=fun _ : J => Bool) z.val.get p :=
    Query.ask_value (L f) (E f) (θ f) (β f) (τ f) ko z.val.get po event
  have read := read_price L E θ β τ M U N V μ he fo f ko po event z.val len
  have base : largest L E θ β τ M U N V μ ε ≤ T := Nat.le_add_right _ _
  have big := (member_paid L E θ β τ M U N V μ ε f).big.trans base
  rw [val]
  exact ⟨rfl,eventFrequency_mem live _ _,acc f event,read,
    Query.include_family (H:=Fintype.card F^650) big (by decide : 128 ≤ 15*familyExponent+1)
      fee (read.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base _)))⟩

end ThresholdCounting.Gcost.CertifiedRows.Dictionary
end
