module

public import BinaryPowers
public import SingleAnswer

@[expose] public section
namespace ThresholdCounting.BinaryPowers
open ProductPanel Counted EmpiricalAnswer

variable {I K : Type} {J : K → Type} {d : ℕ} {ε : ℚ}
    [DecidableEq I] [Fintype I] [Fintype K] [DecidableEq K] [∀ i, Fintype (J i)]
    [∀ i, DecidableEq (J i)] (c : Cube) (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (hd : ∀ i j, ((f i j).support c).card ≤ d) (a : K → ℚ)

/-- The cell encoding together with one traversal of the binary exponents. -/
def length (io : Order I) (ko : Order K) (js : ∀ i, Order (J i))
    (f : ∀ i, J i → Monomial I) (a : K → ℚ) (ε : ℚ) :=
  monoInputSize io ko js f a ε + inputSize ko js f

omit [Fintype K] [Fintype I] [DecidableEq I] [∀ i, Fintype (J i)] in
lemma size_le : monoInputSize io ko js (run c ko js f).val a ε ≤ monoInputSize io ko js f a ε :=
  input_le c io ko js _ f a ε (run_val c ko js f)

omit [Fintype K] [∀ i, Fintype (J i)] in
lemma degree (hd : ∀ i j, ((f i j).support c).card ≤ d) (i : K) (j : J i) :
    (((run c ko js f).val i j).support c).card ≤ d := by
  rw [run_val, support]; exact hd i j

variable [Unique K]

/-- Pass the stored normalized list, not the original exponents, to the solver. -/
def estimate (hd : ∀ i j, ((f i j).support c).card ≤ d) (he : 0 < ε) : Counted ℚ :=
  let g := run c ko js f
  let ans := single (cmonoSolve c io ko js g.val (degree c ko js f hd) a he)
  ⟨ans.val, g.cost + ans.cost⟩

/-- The original comparison is evaluated on signs or bits. Zero exponents,
empty products and repeated coordinates need no promises. -/
theorem estimate_spec (he : 0 < ε) (hr : ε ≤ 1) :
    let result := estimate c io ko js f a hd he
    let test := fun x => decide (a default ≤ ∑ j, (f default j).value c x)
    let N := length io ko js f a ε + ⌈1/ε⌉₊
    result.val ∈ Set.Icc (0 : ℚ) 1 ∧ |result.val - eventMass fairLaw test| ≤ ε ∧
      result.cost ≤ 1 + 32 * N^2 + N^(55861 * 2^d) := by
  intro result test N
  obtain ⟨hi,hevent,hc⟩ := mono_answer c io ko js (run c ko js f).val (degree c ko js f hd) a he hr
  refine ⟨hi,?_, Nat.add_le_add ?_ ?_⟩
  · simp only [run_val, value] at hevent
    exact hevent
  · exact (run_cost c ko js f).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold N length; omega) _)) _)
  · refine hc.trans (Nat.pow_le_pow_left ?_ _)
    have := size_le (ε := ε) c io ko js f a
    unfold N length
    omega

#print axioms estimate_spec
end ThresholdCounting.BinaryPowers
