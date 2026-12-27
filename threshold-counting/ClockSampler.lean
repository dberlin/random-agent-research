module

public import ClockSupport
public import PanelCost

@[expose] public section

/-! Prime enumeration by trial division (instrumented, with value proof) and parameter bounds
for the sampled panel roster (the roster twin itself is in `Clock2Roster`). -/
namespace ThresholdCounting
open Counted Finset

/-- Trial division of `n` by every listed candidate; one charged division per candidate. -/
def ctrial (n : ℕ) : List ℕ → Counted Bool
  | [] => pure true
  | m :: ms => do
    let r ← ctrial n ms
    tick (opCost n m + 1)
    pure (r && (decide (m < 2) || decide (n % m ≠ 0)))

lemma ctrial_val (n : ℕ) (l : List ℕ) :
    (ctrial n l).val = decide (∀ m ∈ l, m < 2 ∨ n % m ≠ 0) := by
  induction l with
  | nil => simp [ctrial]
  | cons m ms ih => simp [ctrial, ih, Bool.and_comm]

lemma ctrial_cost {n N : ℕ} (hn : n ≤ N) (l : List ℕ) (hl : ∀ m ∈ l, m ≤ N) :
    (ctrial n l).cost ≤ l.length * ((4 * N + 5)^2 + 1) := by
  induction l with
  | nil => simp [ctrial]
  | cons m ms ih =>
    have h1 := ih fun k hk => hl k (List.mem_cons_of_mem _ hk)
    have h2 := opCost_le' (Fits.natLe hn) (Fits.natLe (hl m (by simp))) (G := N) le_rfl le_rfl
    simp only [ctrial, bind_cost, tick_cost, pure_cost, List.length_cons]
    rw [Nat.succ_mul]; omega

/-- Primality by trial division by all smaller numbers. -/
def cisPrime (n : ℕ) : Counted Bool := do
  let r ← ctrial n (List.range n)
  pure (decide (2 ≤ n) && r)

lemma cisPrime_val (n : ℕ) : (cisPrime n).val = decide (Nat.Prime n) := by
  simp only [cisPrime, bind_val, pure_val, ctrial_val]
  rw [← Bool.decide_and]
  refine decide_eq_decide.mpr ?_
  rw [Nat.prime_def_lt']
  refine and_congr_right fun _ => ⟨fun h m h2 hm hd => ?_, fun h m hm => ?_⟩
  · rcases h m (List.mem_range.mpr hm) with h' | h'
    · omega
    · exact h' (Nat.mod_eq_zero_of_dvd hd)
  · by_cases h2 : m < 2
    · exact Or.inl h2
    · exact Or.inr fun h0 => h m (by omega) (List.mem_range.mp hm) (Nat.dvd_of_mod_eq_zero h0)

lemma cisPrime_cost {n N : ℕ} (hn : n ≤ N) : (cisPrime n).cost ≤ N * ((4 * N + 5)^2 + 1) := by
  have h := ctrial_cost hn (List.range n) (fun m hm => (List.mem_range.mp hm).le.trans hn)
  rw [List.length_range] at h
  simp only [cisPrime, bind_cost, pure_cost]
  exact (Nat.add_zero _).le.trans (h.trans (Nat.mul_le_mul_right _ hn))

/-- Scan upwards, counting the primes met, until the prime with exactly `i` primes below it. -/
def cprimeScan (i : ℕ) : ℕ → ℕ → ℕ → Counted ℕ
  | 0, n, _ => pure n
  | f+1, n, c => do
    let pr ← cisPrime n
    tick 1
    if pr && c == i then pure n else cprimeScan i f (n+1) (if pr then c+1 else c)

lemma cprimeScan_val (i : ℕ) (f n c : ℕ) (hc : c = Nat.count Nat.Prime n)
    (hn : n ≤ Nat.nth Nat.Prime i) (hf : Nat.nth Nat.Prime i < n + f) :
    (cprimeScan i f n c).val = Nat.nth Nat.Prime i := by
  induction f generalizing n c with
  | zero => omega
  | succ f ih =>
    simp only [cprimeScan, bind_val, cisPrime_val]
    by_cases h : Nat.Prime n ∧ c = i
    · have e : (decide (Nat.Prime n) && c == i) = true := by simp [h.1, h.2]
      simp only [e, ↓reduceIte, pure_val]
      rw [← h.2, hc]
      exact (Nat.nth_count h.1).symm
    · have e : (decide (Nat.Prime n) && c == i) = false := by simpa using h
      simp only [e, Bool.false_eq_true, ↓reduceIte]
      have ne : n ≠ Nat.nth Nat.Prime i := by
        rintro rfl
        exact h ⟨Nat.prime_nth_prime i,
          hc.trans (Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i)⟩
      refine ih (n+1) _ ?_ (by omega) (by omega)
      rw [Nat.count_succ, hc]
      by_cases hp : Nat.Prime n <;> simp [hp]

lemma cprimeScan_cost (i : ℕ) {N : ℕ} (f n c : ℕ) (hf : n + f ≤ N + 1) :
    (cprimeScan i f n c).cost ≤ f * (N * ((4 * N + 5)^2 + 1) + 1) := by
  induction f generalizing n c with
  | zero => simp [cprimeScan]
  | succ f ih =>
    have h1 := cisPrime_cost (n := n) (N := N) (by omega)
    have h2 := ih (n+1) (if (cisPrime n).val then c+1 else c) (by omega)
    simp only [cprimeScan, bind_cost, tick_cost]
    rw [Nat.succ_mul]
    split
    · simp only [pure_cost]; omega
    · omega

/-- The `i`-th prime among the first `K`, found by trial division below `32 (K+1)^2`. -/
def cprimeAt {K : ℕ} (i : Fin K) : Counted ℕ := cprimeScan i.val (32 * (K+1)^2 + 1) 0 0

lemma cprimeAt_val {K : ℕ} (i : Fin K) : (cprimeAt i).val = primeAt i := by
  rw [primeAt_eq]
  refine cprimeScan_val i.val _ 0 0 (by simp) (Nat.zero_le _) ?_
  have := prime_bound i
  rw [primeAt_eq] at this
  omega

abbrev primeB (K : ℕ) : ℕ :=
  (32 * (K+1)^2 + 1) * ((32 * (K+1)^2) * ((4 * (32 * (K+1)^2) + 5)^2 + 1) + 1)

lemma cprimeAt_cost {K : ℕ} (i : Fin K) : (cprimeAt i).cost ≤ primeB K :=
  cprimeScan_cost i.val (N := 32 * (K+1)^2) _ 0 0 (by omega)

/-- Cost of one operation on operands of size at most `G`. -/
abbrev opB (G : ℕ) : ℕ := (4 * G + 5)^2

namespace ProductPanel
variable {K : Type} [DecidableEq K] [Fintype K] {b : K → ℕ} {ε : ℚ}

/-- Number of primes and shifts used by `raw` for every nontrivial box. -/
def rosterPrimes (b : K → ℕ) (ε : ℚ) : ℕ := ⌈4 * (((∑ i, b i : ℕ) : ℚ) + 1) / panelBias b ε⌉₊
def rosterShifts (b : K → ℕ) (ε : ℚ) : ℕ := ⌈32 / (panelBias b ε)^2⌉₊

/-- Operand size used for the parameters derived from the bias `η = panelBias b ε`: `η` is `ε`
divided by a natural number at most `8 (size b)^8`. -/
abbrev biasG (b : K → ℕ) (ε : ℚ) : ℕ :=
  2 * (scalarBits ε + 8 * (PanelCost.size b)^8) + (∑ i, b i) + 8

/-- Operand size inside the sampler (used in `Clock2Roster.csamplingList_cost`): the modulus has at most
`∑ b` bits. -/
abbrev samplerG (b : K → ℕ) (ε : ℚ) : ℕ :=
  (∑ i, b i) + 32 * (rosterPrimes b ε + 1)^2 + rosterShifts b ε + rosterPrimes b ε + 1

lemma panelBias_inv_le (b : K → ℕ) (he : 0 < ε) :
    (panelBias b ε)⁻¹ ≤ (PanelCost.grid (PanelCost.size b) ⌈ε⁻¹⌉₊ : ℚ) := by
  obtain ⟨a, c, d⟩ := panel_parameters b
  have a' : (Fintype.card (K → Bool) : ℝ) ≤ PanelCost.size b := by exact_mod_cast a
  have c' : (Fintype.card (Box b) : ℝ) ≤ (PanelCost.size b : ℝ)^2 := by exact_mod_cast c
  have d' : allowance b ≤ (PanelCost.size b : ℝ)^5 := by simpa [PanelCost.size] using d
  have e : (ε : ℝ)⁻¹ ≤ (⌈ε⁻¹⌉₊ : ℝ) := by exact_mod_cast Nat.le_ceil (ε⁻¹)
  have := allowance_pos b
  have hε : (0:ℝ) < ε := by exact_mod_cast he
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [panelBias_cast, accuracy, inv_div, div_eq_mul_inv]
  calc _ ≤ 8 * (PanelCost.size b : ℝ) * (PanelCost.size b : ℝ)^2 * (PanelCost.size b : ℝ)^5 *
        (⌈ε⁻¹⌉₊ : ℝ) := by gcongr
    _ = _ := by unfold PanelCost.grid; push_cast; ring

lemma rosterPrimes_le (b : K → ℕ) (he : 0 < ε) :
    rosterPrimes b ε ≤ 4 * ((∑ i, b i) + 1) * PanelCost.grid (PanelCost.size b) ⌈ε⁻¹⌉₊ := by
  have h := panelBias_inv_le b he
  rw [rosterPrimes, Nat.ceil_le, div_eq_mul_inv]
  push_cast
  gcongr

lemma rosterShifts_le (b : K → ℕ) (he : 0 < ε) :
    rosterShifts b ε ≤ 32 * (PanelCost.grid (PanelCost.size b) ⌈ε⁻¹⌉₊)^2 := by
  have h := panelBias_inv_le b he
  have h0 : (0:ℚ) ≤ (panelBias b ε)⁻¹ := by
    have : 0 < panelBias b ε := by unfold panelBias; positivity
    positivity
  rw [rosterShifts, Nat.ceil_le, div_eq_mul_inv, ← inv_pow]
  push_cast
  gcongr

end ProductPanel
end ThresholdCounting
