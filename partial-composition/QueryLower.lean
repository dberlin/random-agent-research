module
public import QueryModel
import Mathlib.Tactic.Linarith

@[expose] public section
namespace PartialComposition.Quantum
open Finset
open scoped Classical
noncomputable section

variable {I B : Type} {t : ℕ}

/-- The idle address is constant; a real address selects between two coordinates
using the degree-one indicator `(1 + bit i x) / 2`. -/
private theorem oracle_degree {u : Cube I → Basis I B → ℝ}
    (h : ∀ j, Deg bit t (fun x => u x j)) (j : Basis I B) :
    Deg bit (t+1) (fun x => u x (oracle x j)) := by
  rcases j with ⟨_ | i,b,z⟩
  · exact (h (none,b,z)).mono (Nat.le_succ t)
  · have select : (fun x => u x (oracle x (some i,b,z))) =
        fun x => u x (some i,b,z) +
          (u x (some i,!b,z) - u x (some i,b,z)) * ((1 + bit i x) / 2) := by
      funext x
      cases hx : x i <;> simp [oracle,bit,sgn,hx]
    rw [select]
    have stay := h (some i,b,z)
    exact (stay.mono (Nat.le_succ t)).add
      (((h (some i,!b,z)).sub stay).mul (((Deg.constant 1).add (Deg.var i)).div 2))

variable [Fintype I] [Fintype B] {ψ : State I B}

/-- Both real coordinates of each amplitude have degree at most the query count. -/
theorem Reach.amplitude_degree (h : Reach I B t ψ) (j : Basis I B) :
    Deg bit t (fun x => (ψ x j).re) ∧ Deg bit t (fun x => (ψ x j).im) := by
  induction h generalizing j with
  | start a => exact ⟨Deg.const _, Deg.const _⟩
  | @gate _ prev _ U _ ih =>
    simp only [applyGate, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
    constructor
    · exact Deg.sum univ
        (fun a x => (U j a).re * (prev x a).re - (U j a).im * (prev x a).im)
        (fun a _ => ((ih a).1.smul _).sub ((ih a).2.smul _))
    · exact Deg.sum univ
        (fun a x => (U j a).re * (prev x a).im + (U j a).im * (prev x a).re)
        (fun a _ => ((ih a).2.smul _).add ((ih a).1.smul _))
  | @query _ prev _ ih =>
    exact ⟨oracle_degree (u := fun x a => (prev x a).re) (fun a => (ih a).1) j,
           oracle_degree (u := fun x a => (prev x a).im) (fun a => (ih a).2) j⟩

theorem Reach.probability_degree (h : Reach I B t ψ) (color : Basis I B → Bool) (b : Bool) :
    Deg bit (2*t) (fun x => probability color (ψ x) b) := by
  refine Deg.sum univ (fun j x => if color j = b then Complex.normSq (ψ x j) else 0) ?_
  intro j _
  by_cases hj : color j = b
  · obtain ⟨hr,hi⟩ := h.amplitude_degree j
    simp only [ite_eq_left hj, Complex.normSq_apply, two_mul]
    exact (hr.mul hr).add (hi.mul hi)
  · simp only [ite_eq_right hj]
    exact Deg.constant 0

/-- The signed bias stays bounded on the entire cube, even off the promise. -/
theorem Reach.bias_approx (h : Reach I B t ψ) (color : Basis I B → Bool)
    {f : Promise (Cube I)} (correct : ∀ x b, f x = some b → 2/3 ≤ probability color (ψ x) b) :
    Approx (ordinary I) f (2*t)
      (fun x => probability color (ψ x) true - probability color (ψ x) false) (1/3) := by
  have total (x : Cube I) : probability color (ψ x) true + probability color (ψ x) false = 1 :=
    (probability_sum color (ψ x)).trans (h.normalized x)
  refine ⟨(h.probability_degree color true).sub (h.probability_degree color false), ?_, ?_⟩
  · intro x
    rw [abs_le]
    constructor
    · linarith only [total x, probability_nonneg color (ψ x) true]
    · linarith only [total x, probability_nonneg color (ψ x) false]
  · intro x b hx
    have good := correct x b hx
    cases b <;> simp [sgn] <;> linarith only [total x, good]

theorem query_lower {I : Type} [Fintype I] {f : Promise (Cube I)} {t : ℕ}
    (h : Computes f t) : bdeg f ≤ 2*t := by
  obtain ⟨B,inst,ψ,color,reach,correct⟩ := h
  exact minimum (reach.bias_approx color correct)

#check Reach.amplitude_degree
#print axioms Reach.amplitude_degree
#check Reach.probability_degree
#print axioms Reach.probability_degree
#check Reach.bias_approx
#print axioms Reach.bias_approx
#check query_lower
#print axioms query_lower
end
end PartialComposition.Quantum
