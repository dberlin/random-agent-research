module

public import LiftLists
public import Mathlib.Data.Nat.Log

@[expose] public section
noncomputable section
namespace PartialComposition.Pattern
open scoped Classical
variable {I : Type} {f : Promise (Cube I)} {n m : ℕ}

/-- One common `m`-bit guess. Alice and Bob exchange one check bit each.
    The guessing alphabet is the entire cube, including invalid codes. -/
def Checks (f : Promise (Cube I)) (m : ℕ) :=
  ∀ b : Bool, ∃ (A : Cube (Fin m) → Alice I (Fin 2) → Bool)
    (B : Cube (Fin m) → Bob I (Fin 2) → Bool), ∀ x y a, f (gadget x y) = some a →
      (∑ s, if A s x && B s y then 1 else 0 : ℕ) = if a = b then 1 else 0

/-- In particular unused bit strings cannot create another accepting guess. -/
theorem Upper.checks [Fintype I] (h : Upper f n) (room : n ≤ 2^m) : Checks f m := by
  obtain ⟨⟨T,ft,size,P,covers⟩,_⟩ := h
  let _ := ft
  obtain ⟨enc⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card T ≤ Fintype.card (Cube (Fin m)) by
      simpa only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] using size.trans room)
  intro b
  let A := fun s x => decide (∃ i, enc i = s ∧ P.row i x ∧ P.color i = b)
  let B := fun s y => decide (∃ i, enc i = s ∧ P.col i y)
  refine ⟨A,B,?_⟩
  intro x y a hit
  obtain ⟨i,hr,hc,hb,unique⟩ := covers x y a hit
  have accept (s) : (A s x && B s y) = true ↔ s = enc i ∧ a = b := by
    simp only [A,B,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨⟨j,ej,r,c⟩,⟨k,ek,hk⟩⟩
      have eq := enc.injective (ek.trans ej.symm)
      subst k
      have e := unique j r hk
      subst j
      exact ⟨ej.symm,hb.symm.trans c⟩
    · rintro ⟨rfl,rfl⟩
      exact ⟨⟨i,rfl,hr,hb⟩,⟨i,rfl,hc⟩⟩
  by_cases h : a = b <;> simp [accept,h]

variable [Fintype I]

/-- Both the constant and logarithmic width cases. The unrestricted
    completion in `Upper` and the bit checks use the same literal budget. -/
theorem list_checks {T : Type} [Fintype T] {w : ℕ} (F : T → Finset (I × Bool)) (color : T → Bool)
    (width : ∀ t, (F t).card ≤ w)
    (unique : ∀ z b, f z = some b → ∃ t, (∀ p ∈ F t, z p.1 = p.2) ∧ color t = b ∧
      ∀ u, (∀ p ∈ F u, z p.1 = p.2) → u = t) :
    Upper f (Fintype.card T * 4^w) ∧ Checks f (Nat.clog 2 (Fintype.card T) + 2*w) := by
  have u := lists F color width unique
  refine ⟨u,u.checks ?_⟩
  rw [pow_add,pow_mul,show (2:ℕ)^2 = 4 by decide]
  exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)

end PartialComposition.Pattern
