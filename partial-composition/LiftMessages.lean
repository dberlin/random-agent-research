module

public import LiftBias

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open scoped Classical
variable {I : Type} [Fintype I] {f : Promise (Cube I)}

/-- Alice sends a single fixed-length bit string. -/
def OneWay {J : Type} (f : Promise (Cube J)) (m : ℕ) :=
  ∃ (send : Alice J (Fin 2) → Cube (Fin m)) (decode : Cube (Fin m) → Bob J (Fin 2) → Bool),
    ∀ x y b, f (gadget x y) = some b → decode (send x) y = b

/-- Each player's input consists of exactly twice the number of variables
    in bits. Bob can recover the answer upon receiving Alice's input. -/
theorem one_way (f : Promise (Cube I)) :
    Fintype.card (Bob I (Fin 2)) = 2^(2*Fintype.card I) ∧ OneWay f (2*Fintype.card I) := by
  let e : Alice I (Fin 2) ≃ Cube (Fin (2*Fintype.card I)) := Fintype.equivOfCardEq (by
    simp only [Alice,Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_prod,Fintype.card_fin,
      mul_comm (Fintype.card I) 2])
  constructor
  · simp only [Bob,Cube,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,
      two_mul,pow_add]
  · refine ⟨e,fun z y => (f (gadget (e.symm z) y)).getD false,?_⟩
    intro x y b legal
    simp [legal]

/-- This statement makes no assumption that all quantum protocols satisfy
    the external inequality. It gives the exact consequence for any pair of
    communication count and success probabilities for which it holds. -/
def Price (f : Promise (Cube I)) (D : ℝ) :=
  ∀ (a : ℝ) (c : ℕ) (p : Alice I (Fin 2) → Bob I (Fin 2) → ℝ),
    Success f p → gamma₂ (bias p) ≤ (2:ℝ)^(a*((c:ℝ)+1)) →
    D/26 - 3 ≤ a*((c:ℝ)+1) ∧ (52*(a+3) ≤ D → D ≤ 52*a*c)

lemma Lower.price (h : Lower f) {D : ℝ} (rate : D ≤ bdeg f) : Price f D := by
  intro a c p ok ls
  have ht := h.communication ok ls
  exact ⟨by linarith only [ht,rate],fun ha => by linarith only [ht,rate,ha]⟩

end PartialComposition.Pattern
