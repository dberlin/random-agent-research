module

public import MixedMain
public import MixedSketchInput

@[expose] public section

/-!
# Satisfiability of the hypotheses of Theorem 6

The hypotheses of the counting theorem, apart from the mean hypothesis itself, are satisfiable:
`witnessInput` is a concrete mixed comparison (one bit, one comparison, the single parity
`χ_{{0}}` with coefficient `1`, threshold `0`, non-strict) whose read bound is `1` at every grid
depth, and `witnessRequest` is a request satisfying every premise `Valid R` of the mean
hypothesis, for every `R`. The probability hypothesis `0 ≤ p i ≤ 1` and the tolerance hypothesis
`0 < ε ≤ 1` are satisfied by `p = 1/2`, `ε = 1`.

No cheap witness of the mean hypothesis itself (`MeanOracle R`, let alone `MeanHypothesis`) is
given, and none exists in this development: the structure demands a *deterministic* algorithm
that approximates `E ∏_j exp(i π u_j χ_{a_j}(X))` to within an arbitrary rational `ξ` in
`(N + 1/ξ)^{O_R(1)}` charged bit operations. Brute-force evaluation over all `2^v` words costs
`2^v`, which is not bounded by `(N + ⌈1/ξ⌉)^expo` for a fixed numeral `expo`, so it does not
witness the structure. Already for `R = 1`, where the supplied masks are disjoint and the mean
factorizes as `∏_j (cos(π u_j) + i sin(π u_j) ∏_{i ∈ a_j} (1 - 2 p_i))`, a witness needs a
certified rational approximation of `cos` and `sin` at rational multiples of `π` with charged
cost (the `crationalTurn` machinery of `ClockPhase.lean`), a Fubini argument for the
factorization and an error analysis across the list of factors: on the order of one to two
thousand lines, and for `R ≥ 2` no deterministic polynomial algorithm is known at all. This is
exactly why the paper states it as a hypothesis, and it stays a hypothesis here.
-/


namespace ThresholdCounting.Mixed
open Finset ProductPanel ParityScope

/-- A concrete mixed comparison: one bit, one comparison, no tables, the single parity
`χ_{{0}}` with coefficient `1`, threshold `0`, non-strict. -/
def witnessInput : MixedInput (Fin 1) Unit (fun _ => Fin 0) 0 where
  tab := fun _ j => j.elim0
  par := fun _ => [({0}, 1)]
  thr := fun _ => 0
  strict := fun _ => false

/-- Its answer is the sign of the parity. -/
lemma witnessInput_answer (x : Bits (Fin 1)) :
    witnessInput.answer x () = decide ((0 : ℚ) ≤ (chi {0} x : ℚ)) := by
  unfold MixedInput.answer MixedInput.total parSum witnessInput
  simp

/-- It has exactly one mask. -/
lemma witness_maskList : witnessInput.maskList ordUnit = [{0}] := rfl

/-- **The read bound is satisfiable**: one bit occurs in one mask. -/
theorem witness_readBound (q : ℕ) : witnessInput.ReadBound ordUnit q 1 := by
  intro y
  calc #{a | a ∉ witnessInput.exempt ordUnit q ∧ y ∈ witnessInput.mask ordUnit a}
      ≤ Fintype.card (witnessInput.Mk ordUnit) := card_le_univ _
    _ = 1 := by rw [Fintype.card_fin, witness_maskList]; rfl

/-- A request meeting every premise of the mean hypothesis. -/
def witnessRequest : Request 1 where
  prob := fun _ => 1 / 2
  rots := [({0}, 1 / 2)]
  xi := 1 / 2

/-- **The premises of the mean hypothesis are satisfiable** at every read bound. -/
theorem witnessRequest_valid {R : ℕ} (hR : 1 ≤ R) : witnessRequest.Valid R where
  prob _ := by norm_num [witnessRequest]
  read i := by
    have h : witnessRequest.read i ≤ 1 := by
      unfold Request.read witnessRequest
      simp only [List.countP_cons, List.countP_nil]
      split <;> omega
    exact h.trans hR
  pos := by norm_num [witnessRequest]
  le := by norm_num [witnessRequest]

/-- The probability and tolerance hypotheses are satisfiable. -/
theorem witness_prob_tol :
    (∀ i : Fin 1, 0 ≤ (fun _ : Fin 1 => (1 : ℚ) / 2) i ∧ (fun _ : Fin 1 => (1 : ℚ) / 2) i ≤ 1) ∧
      (0 : ℚ) < 1 ∧ (1 : ℚ) ≤ 1 :=
  ⟨fun _ => by norm_num, by norm_num, le_rfl⟩

end ThresholdCounting.Mixed
