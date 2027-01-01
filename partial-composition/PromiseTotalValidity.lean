module

public import PromiseTotalReset
public import DisjunctionDegree

@[expose] public section
noncomputable section
namespace PartialComposition.ParityReset
open Finset
open scoped Classical
open Weighted

variable {I : Type} {M : ℕ}

open Unbounded Unbounded.TotalOr

/-- Invalid = true, so the existing disjunction theorem can be applied
directly. Complementing signs does not change the bounded degree. -/
def invalid (h : Promise (Cube I)) : Promise (Cube I) := fun x => some (h x).isNone

def validity (h : Promise (Cube I)) : Promise (Cube I) := fun x => some (h x).isSome

def failure (M : ℕ) (h : Promise (Cube I)) : Promise (Fin M → Cube I) :=
  wildcard (J:=fun _ => I) (problem M) (fun _ => invalid h)

lemma failure_true (h : Promise (Cube I)) (x : Fin M → Cube I) :
    failure M h x = some true ↔ parallel M h x = none := by
  rw [failure,positive_iff,invalid_iff]
  simp [invalid]

lemma failure_false (h : Promise (Cube I)) (x : Fin M → Cube I) :
    failure M h x = some false ↔ parallel M h x ≠ none := by
  rw [failure,negative_iff,ne_eq,invalid_iff,not_exists]
  apply forall_congr'
  intro j
  unfold invalid
  cases h (x j) <;> simp

variable [Fintype I]

lemma complement (f : Cube I → Bool) :
    bdeg (fun x => some (!(f x))) ≤ bdeg (fun x => some (f x)) := by
  obtain ⟨p,d,u,l⟩ := optimal (ordinary _) (fun x => some (f x))
  refine minimum (p:=fun x => -p x) ⟨d.neg,fun x => by rw [abs_neg]; exact u x,?_⟩
  intro x b hb
  have a := l x (f x) rfl
  obtain rfl := (Option.some.inj hb).symm
  cases e : f x <;> simp [e,sgn] at a ⊢ <;> exact a

lemma invalid_degree (h : Promise (Cube I)) : bdeg (invalid h) = bdeg (validity h) := by
  apply le_antisymm
  · have e : invalid h = fun x => some (!(h x).isSome) := by
      funext x
      unfold invalid
      cases h x <;> rfl
    rw [e]
    exact complement (fun x => (h x).isSome)
  have e : validity h = fun x => some (!(h x).isNone) := by
    funext x
    unfold validity
    cases h x <;> rfl
  rw [e]
  exact complement (fun x => (h x).isNone)

lemma validity_bound (h : Promise (Cube I)) : bdeg (validity h) ≤ Fintype.card I := by
  let f (x : Cube I) := sgn (h x).isSome
  refine minimum (p:=f) ⟨exactDegree (ordinary I) f,fun _ => (abs_sgn _).le,?_⟩
  intro x b hb
  have e : (h x).isSome = b := Option.some.inj hb
  rw [← e]
  unfold f
  rw [← sq,sgn_sq]
  norm_num

def gateCost (M : ℕ) (h : Promise (Cube I)) :=
  degree (blocks fun _ : Fin M => I) (failure M h)

lemma no_gate (h : Promise (Cube I)) (no : ∀ x, h x ≠ none) : gateCost M h = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine minimum (p:=fun _ => -1) ⟨Deg.const _,fun _ => by norm_num,?_⟩
  intro x b e
  have a := (failure_false h x).mpr (by rw [ne_eq,invalid_iff]; exact fun ⟨j,k⟩ => no _ k)
  rw [show b = false from Option.some.inj (e.symm.trans a)]
  norm_num [sgn]

/-- Charge the actual bounded degree of validity, not a free validity bit. -/
theorem gate_bound (M : ℕ) {h : Promise (Cube I)} (legal : ∃ x b, h x = some b) :
    (gateCost M h:ℝ) ≤ 56700*Real.sqrt M*bdeg (validity h) := by
  by_cases bad : ∃ x, h x = none
  · obtain ⟨x,b,v⟩ := legal
    obtain ⟨y,u⟩ := bad
    have both : Nonconstant (invalid h) := by
      rintro (_|_)
      · exact ⟨x,by simp [invalid,v]⟩
      exact ⟨y,by simp [invalid,u]⟩
    have e := (euclidean_degree (J:=fun _ : Fin M => I) (fun _ => invalid h) (fun _ => both)).2.2
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,invalid_degree] at e
    rw [Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity),← mul_assoc] at e
    exact e
  rw [no_gate h (not_exists.mp bad),Nat.cast_zero]
  positivity

end PartialComposition.ParityReset
