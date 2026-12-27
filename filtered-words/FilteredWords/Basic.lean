module

public import Mathlib

@[expose] public section

/-! # FilteredWords: common imports and finite probability

All randomness in this development is a finite number of fair choices: a random experiment is a
uniformly distributed element of a nonempty finite type `Ω` ("the tape"), the expectation is the
average over `Ω`, and the probability of an event is the expectation of its indicator. Independent
repetitions are modelled by function types `Fin n → Ω`. -/

namespace FilteredWords

open Finset

/-- Expectation of a real random variable on a finite uniform probability space. -/
noncomputable def Ex {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω, f ω) / Fintype.card Ω

/-- Probability of an event on a finite uniform probability space. -/
noncomputable def Pr {Ω : Type*} [Fintype Ω] (A : Ω → Prop) : ℝ := by
  classical exact Ex (fun ω => if A ω then (1 : ℝ) else 0)

end FilteredWords
