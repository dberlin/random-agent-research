module

public import RationalInput
public import ClockStep

@[expose] public section

namespace ThresholdCounting
open Counted

namespace EmpiricalAnswer

variable {P I K : Type} {A : I → Type} {m c : ℕ}

/-- A scan that builds or counts `m` cells: include the end marker, and allow
one cell and one counter increment on operands at most `m` per step. -/
abbrev scanB (m : ℕ) := 1 + m * (1 + (4 * m + 5)^2)

/-- Read one occurrence and consume its charged Boolean exactly once. -/
def indicator (read : P → Counted Bool) (p : P) : Counted ℚ := do
  tick 1
  let b ← read p
  pure (if b then 1 else 0)

lemma indicator_fits (read : P → Counted Bool) (p : P) : Fits (indicator read p).val 0 := by
  simp only [indicator, bind_val, pure_val]
  split
  · exact Fits.one
  · exact Fits.zero

/-- No deduplication: each occurrence contributes its own indicator. The
length pass reads the spine, not the comparisons. -/
def fraction (xs : List P) (read : P → Counted Bool) : Counted ℚ := do
  let n := xs.length
  tick (scanB n)
  let hits ← csum (indicator read) xs
  cdiv hits n

lemma fraction_val (xs : List P) (read : P → Counted Bool) :
    (fraction xs read).val = (xs.map fun p => if (read p).val then (1 : ℚ) else 0).sum /
      xs.length := by
  simp [fraction, csum_val, indicator]

abbrev fractionB (m c : ℕ) := scanB m + (sumB m (1 + c) 0 + (4 * m + 5)^2)

lemma fraction_cost (xs : List P) (read : P → Counted Bool)
    (hc : ∀ p ∈ xs, (read p).cost ≤ c) : (fraction xs read).cost ≤ fractionB xs.length c := by
  have hs := csum_fits (indicator read) xs (fun p _ => indicator_fits read p)
  simp only [zero_add, one_mul] at hs
  have hd := opCost_le' hs (Fits.natSelf xs.length) le_rfl le_rfl
  have ha := csum_cost (indicator read) xs (c := 1 + c)
    (fun p hp => by simpa [indicator] using hc p hp) (fun p _ => indicator_fits read p)
  simp only [fraction, bind_cost, tick_cost, cdiv_cost]
  exact Nat.add_le_add_left (Nat.add_le_add ha hd) _

/-- Enumerate the positions of the output list, not the product space. -/
def run (read : Fin m → Counted Bool) : Counted ℚ := do
  tick (scanB m)
  fraction (List.finRange m) read

abbrev runB (m c : ℕ) := scanB m + fractionB m c

lemma run_cost (read : Fin m → Counted Bool) (hc : ∀ j, (read j).cost ≤ c) :
    (run read).cost ≤ runB m c := by
  have h := fraction_cost (List.finRange m) read (fun j _ => hc j)
  rw [List.length_finRange] at h
  exact Nat.add_le_add_left h _

theorem run_val (D : Fin m → Word A) (f : Word A → Bool) (read : Fin m → Counted Bool)
    (hv : ∀ j, (read j).val = f (D j)) : (run read).val = eventFrequency D f := by
  simp only [run, bind_val, fraction_val, List.length_finRange, hv]
  rw [← List.ofFn_eq_map, List.sum_ofFn, Finset.sum_div, eventFrequency]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases h : f (D j) <;> simp

theorem run_spec (hm : 0 < m) (D : Fin m → Word A) (f : Word A → Bool)
    (read : Fin m → Counted Bool) (hv : ∀ j, (read j).val = f (D j))
    (hc : ∀ j, (read j).cost ≤ c) {p ε : ℚ} (he : |eventFrequency D f - p| ≤ ε) :
    (run read).val = eventFrequency D f ∧ (run read).val ∈ Set.Icc (0 : ℚ) 1 ∧
    |(run read).val - p| ≤ ε ∧ (run read).cost ≤ runB m c := by
  rw [run_val D f read hv]
  exact ⟨rfl, eventFrequency_mem hm D f, he, run_cost read hc⟩

/-- Bind a single-comparison solver once, then read only its already charged
answers. A lookup visits at most `m` rows and one column in the unique row type. -/
def single [Unique K] (solve : SizedRun m ((Fin m → Word A) × (Fin m → K → Bool))) : Counted ℚ :=
  solve.readout fun n out =>
    run fun j => do
      tick (n + 1)
      pure (out.2 j default)

theorem single_spec [Unique K] (hm : 0 < m) (D : Fin m → Word A) (f : Word A → Bool)
    (solve : SizedRun m ((Fin m → Word A) × (Fin m → K → Bool)))
    (hv : ∀ j, solve.val.2 j default = f (D j)) {p ε : ℚ} (he : |eventFrequency D f - p| ≤ ε) :
    (single solve).val = eventFrequency D f ∧ (single solve).val ∈ Set.Icc (0 : ℚ) 1 ∧
    |(single solve).val - p| ≤ ε ∧ (single solve).cost ≤ solve.cost + runB m (m + 1) := by
  let read : Fin m → Counted Bool := fun j => do
    tick (m + 1)
    pure (solve.val.2 j default)
  obtain ⟨h, hi, ha, hb⟩ := run_spec hm D f read hv (c := m + 1)
    (fun _ => by simp [read]) he
  rw [single, SizedRun.readout_eq]
  exact ⟨h, hi, ha, Nat.add_le_add_left hb _⟩

#print axioms run_val
#print axioms run_spec
#print axioms single_spec

end EmpiricalAnswer
end ThresholdCounting
