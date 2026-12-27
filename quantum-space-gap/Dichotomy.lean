module
public import Theorem2

/-! Top-level integration of the constant-space 2QCFA equivalence, the full
two-sided space dichotomy, Theorem 2 (combining upper bound, Monte Carlo and
expected space lower bounds, and almost-everywhere overflow), and the space
hierarchy separation between worst-case `O(s)` and Monte Carlo `O(t)`. -/

@[expose] public section
namespace QuantumSpaceGap
open TwoTrack MeasureTheory WorkMachine TwoTrackUpper Finset
noncomputable section

private theorem acceptedWithin_eq_accepted_of_safe {α : Type} [Fintype α] (M : WorkMachine α)
    {S : ℕ} (hS : 1 ≤ S) {w : List α} (safe : M.Safe S w) :
    M.outcomeLaw w (M.acceptedWithin w S) = M.outcomeLaw w (M.accepted w) := by
  have hEq (Q : M.Frame w → Prop) (inv : M.ShapeInvariant w Q) :
      M.outcomeLaw w (M.acceptedWith w Q) =
        ⨆ N, ENNReal.ofReal (∑ t ∈ range N, M.acceptMassWith w Q t) :=
    le_antisymm (M.acceptedWith_le inv) (iSup_le fun N => M.sum_le_acceptedWith Q N)
  unfold acceptedWithin accepted
  rw [hEq _ (M.peak_invariant w S), hEq _ (M.true_invariant w)]
  refine iSup_congr fun N => congrArg ENNReal.ofReal (sum_congr rfl fun t _ => ?_)
  unfold acceptMassWith
  refine sum_congr rfl fun h _ => ?_
  by_cases hle : (M.run w t h).peak ≤ S
  · simp [hle]
  · have hz : (M.run w t h).wave = 0 := by
      by_contra nz
      exact hle ((M.safe_iff_histories w hS).mp safe t h nz)
    have hm : (M.run w t h).mass = 0 := by
      simp [Frame.mass, hz, Wave.restrict, Matrix.vecMulVec, Matrix.trace]
    simp [hle, hm]

/-- **Constant space equals 2QCFA:** a language is recognizable in constant
worst-case space (with bounded error and expected polynomial time) if and only
if it is recognizable by a 1-cell `WorkMachine` (`worstCaseSpace n ≤ 1`). -/
theorem InConstSpace_iff_2qcfa {α : Type} [Fintype α] {L : Set (List α)} :
    InConstSpace L ↔
      ∃ (M : WorkMachine α) (ε : ℝ) (k : ℕ),
        0 ≤ ε ∧ ε < 1 / 2 ∧
        (∀ w ∈ L, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w)) ∧
        (∀ w, w ∉ L → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) ∧
        (∀ w, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) ∧
        (∀ n, M.worstCaseSpace n ≤ 1) := by
  constructor
  · rintro ⟨M, ε, k, S, hε0, hε, hmem, hnon, htime, hS⟩
    let T := max S 1
    have hT : 1 ≤ T := le_max_right S 1
    have hsafe : ∀ w : List α, M.Safe T w := fun w => by
      rw [M.safe_iff_histories w hT]
      intro t h nz
      have hk : (M.run w t h).peak ∈ M.historyPeaks w := ⟨t, h, nz, rfl⟩
      have hpk : ((M.run w t h).peak : ℕ∞) ≤ M.worstCaseSpace w.length := by
        simp only [worstCaseSpace, essSup_space]
        exact le_iSup_of_le w (le_iSup_of_le rfl (le_iSup₂_of_le _ hk le_rfl))
      exact Nat.cast_le.mp (hpk.trans ((hS w.length).trans (Nat.cast_le.mpr (le_max_left S 1))))
    have hacc (w : List α) :
        (M.absorbCap T hT).outcomeLaw w ((M.absorbCap T hT).accepted w) =
          M.outcomeLaw w (M.accepted w) := by
      change (M.rejectOnOverflow T hT).outcomeLaw w ((M.rejectOnOverflow T hT).accepted w) = _
      rw [M.rejectOnOverflow_accepted_eq T hT w]
      exact acceptedWithin_eq_accepted_of_safe M hT (hsafe w)
    refine ⟨M.absorbCap T hT, ε, k, hε0, hε,
      fun w hw => by rw [hacc w]; exact hmem w hw,
      fun w hw => by rw [hacc w]; exact hnon w hw,
      fun w => (M.rejectOnOverflow_expectedTime_le T hT w).trans (htime w),
      fun n => M.rejectOnOverflow_space_one T hT n⟩
  · rintro ⟨M, ε, k, hε0, hε, hmem, hnon, htime, h1⟩
    exact ⟨M, ε, k, 1, hε0, hε, hmem, hnon, htime, fun n => by simpa using h1 n⟩

/-- **Full two-sided space dichotomy:** for any monotone `s : ℕ → ℕ` with
`∀ n, 1 ≤ s n`, worst-case `O(s)` space strictly contains constant space if and
only if `s = Ω(log log n)`. -/
theorem dichotomy_iff {s : ℕ → ℕ} (mono : Monotone s) (_hpos : ∀ n, 1 ≤ s n) :
    (∃ L : Set (List TwoTrack.Sym), InWorstSpace s L ∧ ¬ InConstSpace L) ↔
      (∃ c n₀, ∀ n ≥ n₀, Nat.log 2 (Nat.log 2 n) ≤ c * s n) :=
  dichotomy mono

/-- **Theorem 2 (complete):** combines the deterministic `O(s)`-space upper
bound (`twoTrack_upper_bound`) with the Monte Carlo space lower bound
(`lang_space_lower_bound`), expected peak space lower bound
(`lang_expected_space_lower_bound`), and almost-everywhere overflow
(`almost_everywhere_overflow`). -/
theorem theorem2_full (s : ℕ → ℕ) (spos : ∀ n, 1 ≤ s n)
    (low : ∃ c n₁, ∀ n ≥ n₁, Nat.log 2 (Nat.log 2 n) ≤ c * s n)
    (up : ∃ b, ∀ n, s n ≤ b * (Nat.log 2 n + 1))
    (T : BinaryTransducer s) :
    ∃ C : ℕ, 1 ≤ C ∧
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
        ∃ c n₀ : ℕ, ∀ n ≥ n₀, s n ≤ c * ⌈4 * E n / (1 - 2 * ε)⌉₊) ∧
      (∀ (M : WorkMachine Sym) (ε : ℝ), 0 ≤ ε →
        ∀ (K : ℕ → ℕ) (k : ℕ), (∀ n, 1 ≤ K n) → (∀ n, K n ≤ n ^ k + k) →
        (∀ w ∈ Lang s C, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w)) →
        (∀ w, w ∉ Lang s C → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε) →
        ∃ a : ℝ, 0 < a ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ u : List Ruler.Symbol,
          Ruler.Valid u → u.length = n →
          let h := 2 ^ (ell s C n - 1)
          let S := Nat.floor (a * (s n : ℝ))
          let Cheap : (Fin h → Bool) → Prop :=
            fun x => ε + 1 / (n : ℝ) ≤ M.acceptWithin (pre u h x ++ suf u h x) S (K n)
          (Fintype.card {x : Fin h → Bool // Cheap x} : ℝ) / (2 ^ h : ℝ) ≤
            (2 : ℝ) ^ (-(h : ℝ) / 2) ∧
          ∀ x : Fin h → Bool, ¬ Cheap x →
            let w := pre u h x ++ suf u h x
            ENNReal.ofReal (1 - 2 * ε - 1 / (n : ℝ)) ≤
              M.outcomeLaw w (M.accepted w ∩ ({ω | ¬ M.space w ω ≤ S} ∪ (M.acceptedBy w (K n))ᶜ))) := by
  obtain ⟨c, n₁, hc⟩ := low
  obtain ⟨b, hb⟩ := up
  have lowC : ∀ n ≥ n₁, 2 * Nat.log 2 (Nat.log 2 n) ≤ (2 * c + 1) * s n := by
    intro n hn
    have := hc n hn
    nlinarith [spos n]
  refine ⟨2 * c + 1, by omega,
    twoTrack_upper_bound (2 * c + 1) T (LogLogLower.everywhere ⟨c, n₁, hc⟩) ⟨b, hb⟩,
    fun M ε hε0 hε k S member nonmember time =>
      lang_space_lower_bound s (2 * c + 1) (by omega) spos lowC hb M hε0 hε k S member
        nonmember time,
    fun M ε hε0 hε k E member nonmember time espace =>
      lang_expected_space_lower_bound s (2 * c + 1) (by omega) spos lowC hb M hε0 hε k E
        member nonmember time espace,
    fun M ε hε0 K k hKpos hKpoly member nonmember =>
      almost_everywhere_overflow s (2 * c + 1) (by omega) lowC hb M hε0 K k hKpos hKpoly
        member nonmember⟩

/-- **Space hierarchy separation:** for any `s` with a `BinaryTransducer s` in
`[Ω(log log n), O(log n)]` and any `t` with `∀ c n₀, ∃ n ≥ n₀, c * t n < s n`,
the two-track language `TwoTrack.Lang s C` lies in worst-case `O(s)` space but
not in Monte Carlo `O(t)` space. -/
theorem space_hierarchy {s t : ℕ → ℕ} (C : ℕ) (hC : 1 ≤ C)
    (spos : ∀ n, 1 ≤ s n)
    {n₁ : ℕ} (low : ∀ n ≥ n₁, 2 * Nat.log 2 (Nat.log 2 n) ≤ C * s n)
    (up : ∃ b, ∀ n, s n ≤ b * (Nat.log 2 n + 1))
    (T : BinaryTransducer s)
    (hgap : ∀ c n₀, ∃ n ≥ n₀, c * t n < s n) :
    InWorstSpace s (Lang s C) ∧ ¬ InMonteCarloSpace t (Lang s C) := by
  have hlow : LogLogLower s := ⟨C, n₁, fun n hn => by have := low n hn; omega⟩
  obtain ⟨b, hb⟩ := up
  constructor
  · obtain ⟨D, acc, rej, ⟨A, B, space⟩, k, time⟩ :=
      twoTrack_upper_bound C T hlow.everywhere ⟨b, hb⟩
    refine ⟨D, 0, k, A, B, le_rfl, by norm_num, fun w hw => ?_, fun w hw => ?_, time, space⟩
    · rw [acc w hw]; simp
    · rw [rej w hw]; simp
  · rintro ⟨M, ε, k, A, B, hε0, hε, member, nonmember, time⟩
    obtain ⟨c, n₀, hc⟩ := lang_space_lower_bound s C hC spos low hb M hε0 hε k
      (fun n => A * t n + B) member nonmember (fun w _ => time w)
    let m := C * (2 * c * B + 1)
    let n₂ := max n₁ (2 ^ 2 ^ m)
    obtain ⟨n, hn, hlt⟩ := hgap (2 * c * A) (max n₀ n₂)
    have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
    have hn2 : n₂ ≤ n := (le_max_right _ _).trans hn
    have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn2
    have hpow : 2 ^ 2 ^ m ≤ n := (le_max_right _ _).trans hn2
    have hlog1 : 2 ^ m ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) hpow
    have hlog2 : m ≤ Nat.log 2 (Nat.log 2 n) := Nat.le_log_of_pow_le (by decide) hlog1
    have hCs : C * (2 * c * B + 1) ≤ C * s n := by
      have := low n hn1
      omega
    have hs_big : 2 * c * B + 1 ≤ s n := Nat.le_of_mul_le_mul_left hCs (by omega)
    have hle : s n ≤ c * (A * t n + B) := hc n hn0
    have hlin : s n ≤ 2 * c * A * t n := by nlinarith
    omega

end
end QuantumSpaceGap
