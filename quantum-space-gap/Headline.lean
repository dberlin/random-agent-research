module
public import SpaceLaw
public import Fooling
public import Hierarchy
public import Witness
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Final statements. The machine model is `WorkMachine` (Say's model with a
classical input head, a classical work tape, a qubit work tape and a fixed
register, the instrument selected by the classical control; arbitrary complex
amplitudes). Worst-case space is `WorkMachine.worstCaseSpace`: the supremum
over words of a length of the essential supremum, under the law of the
measured outcomes, of the number of work cells used. -/

@[expose] public section
namespace QuantumSpaceGap.WorkMachine
open MeasureTheory
variable {α : Type} [Fintype α] (M : WorkMachine α)

theorem worstCaseSpace_eq (n : ℕ) :
    M.worstCaseSpace n = ⨆ w : List α, ⨆ _ : w.length = n, ⨆ k ∈ M.historyPeaks w, (k : ℕ∞) := by
  simp only [worstCaseSpace, essSup_space]

theorem peak_le_worstCaseSpace {w : List α} {k : ℕ} (hk : k ∈ M.historyPeaks w) :
    (k : ℕ∞) ≤ M.worstCaseSpace w.length := by
  rw [worstCaseSpace_eq]
  exact le_iSup_of_le w (le_iSup_of_le rfl (le_iSup₂_of_le k hk le_rfl))

theorem worstCaseSpace_le_iff (n S : ℕ) (hS : 1 ≤ S) :
    M.worstCaseSpace n ≤ S ↔ ∀ w : List α, w.length = n → M.Safe S w := by
  rw [worstCaseSpace_eq]
  simp only [iSup_le_iff, Nat.cast_le]
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  rw [M.safe_iff_histories w hS]
  constructor
  · intro le t h nz
    exact le _ ⟨t, h, nz, rfl⟩
  · rintro le _ ⟨t, h, nz, rfl⟩
    exact le t h nz

/-- **Theorem 1 (window gap).** If the worst-case space is finite at every
length but unbounded, then for some `K > 0`, every window of `L` consecutive
lengths, for all large `L` and every start `m`, contains a length whose
worst-case space is at least `log log L / K`. There is no correctness,
halting, time or amplitude hypothesis. -/
theorem window_gap (finite : ∀ n, M.worstCaseSpace n < ⊤)
    (unbounded : ∀ B : ℕ, ∃ n, (B : ℕ∞) < M.worstCaseSpace n) :
    ∃ K : ℕ, 0 < K ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ, ∃ n, m ≤ n ∧ n < m + L ∧
      ((Nat.log 2 (Nat.log 2 L) : ℕ) : ℕ∞) ≤ K * M.worstCaseSpace n := by
  have bound (x : List α) : BddAbove (M.historyPeaks x) := by
    obtain ⟨B, hB⟩ := ENat.ne_top_iff_exists.mp (finite x.length).ne
    exact ⟨B, fun k hk => Nat.cast_le.mp ((M.peak_le_worstCaseSpace hk).trans_eq hB.symm)⟩
  have large (B : ℕ) : ∃ x n, n ∈ M.historyPeaks x ∧ B < n := by
    obtain ⟨n, hn⟩ := unbounded B
    rw [worstCaseSpace_eq] at hn
    simp only [lt_iSup_iff] at hn
    obtain ⟨x, _, k, hk, lt⟩ := hn
    exact ⟨x, k, hk, Nat.cast_lt.mp lt⟩
  obtain ⟨K, hK, L₀, window⟩ := M.windows_of_histories bound large
  refine ⟨K, hK, L₀, fun L hL m => ?_⟩
  obtain ⟨x, k, hm, hlt, hk, low⟩ := window L hL m
  refine ⟨x.length, hm, hlt, ?_⟩
  calc ((Nat.log 2 (Nat.log 2 L) : ℕ) : ℕ∞) ≤ ((K * k : ℕ) : ℕ∞) := Nat.cast_le.mpr low
    _ = K * (k : ℕ∞) := by push_cast; rfl
    _ ≤ K * M.worstCaseSpace x.length := mul_le_mul_right (M.peak_le_worstCaseSpace hk) _

/-- The floor of the double logarithm loses at most a factor two. -/
private theorem logb_logb_le {L : ℕ} (hL : 16 ≤ L) :
    Real.logb 2 (Real.logb 2 L) ≤ 2 * (Nat.log 2 (Nat.log 2 L) : ℕ) := by
  have upper (n : ℕ) (hn : 1 ≤ n) : Real.logb 2 n < Nat.log 2 n + 1 := by
    have lt : (n : ℝ) < (2 : ℝ) ^ (Nat.log 2 n + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by decide) n
    have pos : (0 : ℝ) < n := by exact_mod_cast hn
    calc Real.logb 2 n < Real.logb 2 ((2 : ℝ) ^ (Nat.log 2 n + 1)) :=
          Real.logb_lt_logb (by norm_num) pos lt
      _ = Nat.log 2 n + 1 := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
          push_cast
          ring
  let a := Nat.log 2 L
  have ha : 4 ≤ a := Nat.le_log_of_pow_le (by decide) (show 2 ^ 4 ≤ L from hL)
  let b := Nat.log 2 a
  have hb : 2 ≤ b := Nat.le_log_of_pow_le (by decide) (show 2 ^ 2 ≤ a from ha)
  have h1 : Real.logb 2 L < a + 1 := upper L (by omega)
  have pos : 0 < Real.logb 2 L := Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < L))
  have h2 : Real.logb 2 (Real.logb 2 L) ≤ Real.logb 2 (2 * a) := by
    apply Real.logb_le_logb_of_le (by norm_num) pos
    have : (4 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have h3 : Real.logb 2 (2 * a) = 1 + Real.logb 2 a := by
    rw [Real.logb_mul (by norm_num) (by exact_mod_cast (by omega : a ≠ 0)), Real.logb_self_eq_one
      (by norm_num)]
  have h4 : Real.logb 2 a < b + 1 := upper a (by omega)
  have h5 : (2 : ℝ) ≤ b := by exact_mod_cast hb
  change _ ≤ 2 * (b : ℝ)
  linarith

/-- **Theorem 1 with real logarithms**: `max_{m ≤ n < m+L} u(n) ≥ c log log L`
for a constant `c > 0` depending only on the machine. -/
theorem window_gap_real (finite : ∀ n, M.worstCaseSpace n < ⊤)
    (unbounded : ∀ B : ℕ, ∃ n, (B : ℕ∞) < M.worstCaseSpace n) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ m : ℕ, ∃ n, m ≤ n ∧ n < m + L ∧
      c * Real.logb 2 (Real.logb 2 L) ≤ (M.worstCaseSpace n).toNat := by
  obtain ⟨K, hK, L₀, window⟩ := M.window_gap finite unbounded
  refine ⟨1 / (2 * K), by positivity, max L₀ 16, fun L hL m => ?_⟩
  obtain ⟨n, hm, hlt, low⟩ := window L ((le_max_left ..).trans hL) m
  refine ⟨n, hm, hlt, ?_⟩
  obtain ⟨u, hu⟩ := ENat.ne_top_iff_exists.mp (finite n).ne
  rw [← hu] at low ⊢
  have low' : Nat.log 2 (Nat.log 2 L) ≤ K * u := by exact_mod_cast low
  have real : ((Nat.log 2 (Nat.log 2 L) : ℕ) : ℝ) ≤ K * u := by exact_mod_cast low'
  have dl := logb_logb_le ((le_max_right ..).trans hL)
  have kpos : (0 : ℝ) < K := by exact_mod_cast hK
  rw [ENat.toNat_natCast, one_div, inv_mul_le_iff₀ (by positivity)]
  nlinarith

/-- **Necessity in the dichotomy.** If a nondecreasing budget `s` is not
`Ω(log log n)` and the worst-case space is `O(s)`, then the worst-case space
is bounded by a constant: the machine is a constant-space machine. -/
theorem constant_of_small_budget {s : ℕ → ℕ} (mono : Monotone s) (A B : ℕ)
    (budget : ∀ n, M.worstCaseSpace n ≤ (A * s n + B : ℕ))
    (small : ∀ L : ℕ, 0 < L → ∀ N : ℕ, ∃ n ≥ N, L * s n < Nat.log 2 (Nat.log 2 n)) :
    ∃ S : ℕ, ∀ n, M.worstCaseSpace n ≤ S := by
  obtain ⟨S, hS, safe⟩ := M.collapse mono A B (fun w S hS le =>
    (M.worstCaseSpace_le_iff w.length S hS).mp
      ((budget w.length).trans (Nat.cast_le.mpr le)) w rfl) small
  exact ⟨S, fun n => (M.worstCaseSpace_le_iff n S hS).mpr fun w _ => safe w⟩

/-! ## Theorem 2: the lower bound at one cut

This file has the quantitative inequality at one cut. The full Theorem 2
(`exact_length_hierarchy`) and the two-sided dichotomy (`dichotomy`) are in
`Theorem2.lean`, which imports this file. -/

/-- **Theorem 2, quantitative lower bound at one cut.** A fooling family of
`2 ^ h` words `p i ++ z i` at one cut (crossed words `p i ++ z j` accepted
with probability at most `ε < 1/2`), each diagonal word accepted with
probability at least `1 - ε` on runs using at most `S` work cells, with
expected running time at most `T` on the diagonal, forces
`h ≤ 2 ^ (2 (rate (S + 1) + 2)) · log₂ (1 + 4 K / (1 - 2 ε))` whenever
`K ≥ 4 T / (1 - 2 ε)`. Here `rate` depends on the machine only. -/
theorem single_cut_lower_bound {ι : Type*} [Fintype ι] (S : ℕ) (hS : 1 ≤ S)
    (p z : ι → List α) {ε T : ℝ} (hε : ε < 1 / 2) {K : ℕ} (hK : 0 < K)
    (hTK : 4 * T ≤ (1 - 2 * ε) * K) (h : ℕ) (card : Fintype.card ι = 2 ^ h)
    (time : ∀ i N, ∑ t ∈ Finset.range N, M.aliveMass (p i ++ z i) t ≤ T)
    (diag : ∀ i, ∀ δ > 0, ∃ T', 1 - ε - δ ≤ M.acceptWithin (p i ++ z i) S T')
    (cross : ∀ i j, i ≠ j → ∀ T', M.acceptBy (p i ++ z j) T' ≤ ε) :
    (h : ℝ) ≤ 2 ^ (2 * (M.rate * (S + 1) + 2)) * Real.logb 2 (1 + 4 * K / (1 - 2 * ε)) :=
  M.fooling_space_bound S hS p z hε hK hTK h card time diag cross

end QuantumSpaceGap.WorkMachine

#print axioms QuantumSpaceGap.WorkMachine.window_gap
#print axioms QuantumSpaceGap.WorkMachine.window_gap_real
#print axioms QuantumSpaceGap.WorkMachine.constant_of_small_budget
#print axioms QuantumSpaceGap.CappedInstrument.cut_packing
#print axioms QuantumSpaceGap.WorkMachine.cut_bound
#print axioms QuantumSpaceGap.WorkMachine.single_cut_lower_bound
#print axioms QuantumSpaceGap.WorkMachine.fooling_space_law
#print axioms QuantumSpaceGap.WorkMachine.lang_space_lower_bound
#print axioms QuantumSpaceGap.WorkMachine.lang_expected_space_lower_bound
#print axioms QuantumSpaceGap.exists_finite_unbounded
