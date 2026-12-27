module
public import Hierarchy
public import Witness
public import TwoTrackUpper
public import AlmostEverywhere
public import ConstCap

/-! Theorem 2 (exact-length hierarchy) and the two-sided dichotomy, assembled
from the lower bound (`Hierarchy`), the deterministic recognizer
(`TwoTrackUpper`) and the class predicates (`AlmostEverywhere`). -/

@[expose] public section
namespace QuantumSpaceGap
open TwoTrack MeasureTheory WorkMachine TwoTrackUpper
noncomputable section

/-- `s = Ω(log log n)`. -/
def LogLogLower (s : ℕ → ℕ) : Prop := ∃ c n₀, ∀ n ≥ n₀, Nat.log 2 (Nat.log 2 n) ≤ c * s n

/-- `s = O(log n)`. -/
def LogUpper (s : ℕ → ℕ) : Prop := ∃ b, ∀ n, s n ≤ b * (Nat.log 2 n + 1)

theorem LogLogLower.everywhere {s : ℕ → ℕ} (h : LogLogLower s) :
    ∃ c₁, ∀ n, Nat.log 2 (Nat.log 2 n) ≤ c₁ * s n + c₁ := by
  obtain ⟨c, n₀, h⟩ := h
  refine ⟨max c n₀, fun n => ?_⟩
  rcases Nat.lt_or_ge n n₀ with lt | ge
  · have h1 : Nat.log 2 (Nat.log 2 n) ≤ n :=
      (Nat.log_le_self 2 _).trans (Nat.log_le_self 2 _)
    have := le_max_right c n₀
    omega
  · have h1 := h n ge
    have h2 : c * s n ≤ max c n₀ * s n := Nat.mul_le_mul_right _ (le_max_left c n₀)
    omega

/-- **Theorem 2 (exact-length hierarchy).** Let `s` be positive,
`Ω(log log n)` and `O(log n)`, and computable from `bits n` by a transducer
whose registers hold `O(s n)` bits. Then for a suitable constant `C` the
two-track language `Lang s C` satisfies:

* (upper bound) a deterministic machine recognizes it with acceptance
  probability exactly `1` on members and `0` on nonmembers, worst-case space
  `O(s n)` and polynomial expected running time;
* (Monte Carlo space) every machine recognizing it with error `ε < 1/2` in
  expected polynomial time, accepting members with probability at least
  `1 - ε` on runs using at most `S n` work cells, has `s n ≤ c * S n` at every
  sufficiently large length;
* (expected space) the same with expected peak space at most `E n` on members:
  `s n ≤ c * ⌈4 E n / (1 - 2 ε)⌉`. -/
theorem exact_length_hierarchy (s : ℕ → ℕ) (spos : ∀ n, 1 ≤ s n) (low : LogLogLower s)
    (up : LogUpper s) (T : BinaryTransducer s) :
    ∃ C : ℕ,
      (∃ D : WorkMachine Sym,
        (∀ w, w ∈ Lang s C → D.outcomeLaw w (D.accepted w) = 1) ∧
        (∀ w, w ∉ Lang s C → D.outcomeLaw w (D.accepted w) = 0) ∧
        (∃ A B : ℕ, ∀ n, D.worstCaseSpace n ≤ (A * s n + B : ℕ)) ∧
        (∃ k : ℕ, ∀ w, D.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k))) ∧
      (∀ (M : WorkMachine Sym) (ε : ℝ), 0 ≤ ε → ε < 1 / 2 → ∀ (k : ℕ) (S : ℕ → ℕ),
        (∀ w ∈ Lang s C, ENNReal.ofReal (1 - ε) ≤
          M.outcomeLaw w (M.accepted w ∩ {ω | M.space w ω ≤ S w.length})) →
        (∀ w, w ∉ Lang s C → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) →
        (∀ w ∈ Lang s C, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) →
        ∃ c n₀ : ℕ, ∀ n ≥ n₀, s n ≤ c * S n) ∧
      (∀ (M : WorkMachine Sym) (ε : ℝ), 0 ≤ ε → ε < 1 / 2 → ∀ (k : ℕ) (E : ℕ → ℝ),
        (∀ w ∈ Lang s C, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w)) →
        (∀ w, w ∉ Lang s C → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) →
        (∀ w ∈ Lang s C, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) →
        (∀ w ∈ Lang s C,
          ∫⁻ ω, (M.space w ω : ENNReal) ∂M.outcomeLaw w ≤ ENNReal.ofReal (E w.length)) →
        ∃ c n₀ : ℕ, ∀ n ≥ n₀, s n ≤ c * ⌈4 * E n / (1 - 2 * ε)⌉₊) := by
  obtain ⟨c, n₁, hc⟩ := low
  obtain ⟨b, hb⟩ := up
  have lowC : ∀ n ≥ n₁, 2 * Nat.log 2 (Nat.log 2 n) ≤ (2 * c + 1) * s n := by
    intro n hn
    have := hc n hn
    nlinarith [spos n]
  refine ⟨2 * c + 1, twoTrack_upper_bound (2 * c + 1) T (LogLogLower.everywhere ⟨c, n₁, hc⟩)
    ⟨b, hb⟩, ?_, ?_⟩
  · intro M ε hε0 hε k S member nonmember time
    exact lang_space_lower_bound s (2 * c + 1) (by omega) spos lowC hb M hε0 hε k S member
      nonmember time
  · intro M ε hε0 hε k E member nonmember time espace
    exact lang_expected_space_lower_bound s (2 * c + 1) (by omega) spos lowC hb M hε0 hε k E
      member nonmember time espace

/-- The log-log scale used for the separating language of the dichotomy. -/
def loglog (n : ℕ) : ℕ := max 1 (Nat.log 2 (Nat.log 2 n))

theorem loglog_unbounded (B : ℕ) : ∃ n₀, ∀ n ≥ n₀, B < loglog n := by
  refine ⟨2 ^ 2 ^ (B + 1), fun n hn => ?_⟩
  have h1 : 2 ^ (B + 1) ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hn
  have h2 : B + 1 ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by decide) h1
  exact lt_of_lt_of_le (by omega) (le_max_right _ _)

/-- The two-track language at the log-log scale is not recognizable in
constant space with bounded error and expected polynomial time. -/
theorem lang_loglog_not_const : ¬ InConstSpace (Lang loglog 2) := by
  intro h
  obtain ⟨M, ε, k, A, B, hε0, hε, member, nonmember, time⟩ :=
    inWorstSpace_subset_inMonteCarloSpace (inConstSpace_iff_inWorstSpace_one.mp h)
  obtain ⟨c, n₀, hc⟩ := lang_space_lower_bound loglog 2 (by decide)
    (fun n => le_max_left _ _) (n₁ := 0)
    (fun n _ => by
      have : Nat.log 2 (Nat.log 2 n) ≤ loglog n := le_max_right _ _
      omega)
    (b := 1)
    (fun n => by
      have : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
      rw [loglog]
      omega)
    M hε0 hε k (fun _ => A * 1 + B) member nonmember (fun w _ => time w)
  obtain ⟨n₂, hn₂⟩ := loglog_unbounded (c * (A * 1 + B))
  have h1 := hc (max n₀ n₂) (le_max_left _ _)
  have h2 := hn₂ (max n₀ n₂) (le_max_right _ _)
  omega

/-- The two-track language at the log-log scale is recognizable in worst-case
`O(s)` space whenever `s = Ω(log log n)`. -/
theorem lang_loglog_inWorstSpace {s : ℕ → ℕ} (low : LogLogLower s) :
    InWorstSpace s (Lang loglog 2) := by
  obtain ⟨D, acc, rej, ⟨A, B, space⟩, k, time⟩ := twoTrack_upper_bound_loglog 2
  obtain ⟨c₁, hc₁⟩ := low.everywhere
  refine ⟨D, 0, k, A * c₁, A * (c₁ + 1) + B, le_rfl, by norm_num, fun w hw => ?_,
    fun w hw => ?_, time, fun n => (space n).trans (Nat.cast_le.mpr ?_)⟩
  · rw [acc w hw]
    simp
  · rw [rej w hw]
    simp
  · have h1 : max 1 (Nat.log 2 (Nat.log 2 n)) ≤ c₁ * s n + (c₁ + 1) := by
      have := hc₁ n
      omega
    calc A * max 1 (Nat.log 2 (Nat.log 2 n)) + B ≤ A * (c₁ * s n + (c₁ + 1)) + B := by
          have := Nat.mul_le_mul_left A h1
          omega
      _ = A * c₁ * s n + (A * (c₁ + 1) + B) := by ring

/-- **Dichotomy.** For a nondecreasing budget `s`, bounded-error expected
polynomial time with worst-case `O(s)` space strictly contains its
constant-space counterpart if and only if `s = Ω(log log n)`. (The inclusion
of constant space in `O(s)` space is `inConstSpace_subset_inWorstSpace`.) -/
theorem dichotomy {s : ℕ → ℕ} (mono : Monotone s) :
    (∃ L : Set (List Sym), InWorstSpace s L ∧ ¬ InConstSpace L) ↔ LogLogLower s := by
  constructor
  · rintro ⟨L, hL, hnot⟩
    by_contra small
    exact hnot (dichotomy_necessity mono small hL)
  · intro low
    exact ⟨Lang loglog 2, lang_loglog_inWorstSpace low, lang_loglog_not_const⟩

/-- **Non-vacuity of Theorem 2.** The log-log scale satisfies every hypothesis
of `exact_length_hierarchy`. -/
theorem exact_length_hierarchy_loglog :
    (∀ n, 1 ≤ loglog n) ∧ LogLogLower loglog ∧ LogUpper loglog ∧
      Nonempty (BinaryTransducer loglog) :=
  ⟨fun n => le_max_left _ _, ⟨1, 0, fun n _ => by
      have : Nat.log 2 (Nat.log 2 n) ≤ loglog n := le_max_right _ _
      omega⟩,
    ⟨1, fun n => by
      have : Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := Nat.log_le_self 2 _
      rw [loglog]
      omega⟩, ⟨logLogTransducer⟩⟩

end
end QuantumSpaceGap

#print axioms QuantumSpaceGap.exact_length_hierarchy
#print axioms QuantumSpaceGap.dichotomy
#print axioms QuantumSpaceGap.exact_length_hierarchy_loglog
#print axioms QuantumSpaceGap.WorkMachine.almost_everywhere_overflow
#print axioms QuantumSpaceGap.WorkMachine.constant_space_is_2qcfa
