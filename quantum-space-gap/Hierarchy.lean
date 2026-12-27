module
public import Events
public import Language
public import Mathlib.Basic.Real.ENatENNReal

/-! The lower bound of Theorem 2 for the two-track language: every
bounded-error recognizer in expected polynomial time needs Monte Carlo space
of order `s(n)` at every sufficiently large length. -/

@[expose] public section
namespace QuantumSpaceGap
open TwoTrack MeasureTheory
noncomputable section

namespace WorkMachine

theorem one_le_space {α : Type} [Fintype α] (M : WorkMachine α) (w : List α)
    (ω : ℕ → Option (Fin M.outcomes)) : 1 ≤ M.space w ω :=
  le_iSup_of_le 0 (le_iSup_of_le Fin.elim0 (le_iSup_of_le (by simp [Process.hist])
    (by simp [run, initialFrame])))

/-- The logarithmic factor of the packing bound is polynomial in `log n`. -/
theorem log_bound {g : ℝ} (hg : 0 < g) (G k n : ℕ) (hG : 4 / g ≤ G) (hn : 2 ≤ n) :
    Real.logb 2 (1 + 4 * ((G * (n ^ k + k) + 1 : ℕ) : ℝ) / g) ≤
      2 ^ ((1 + G + G ^ 2 * (k + 1)) + k + Nat.log 2 (Nat.log 2 n) + 1) := by
  set A := 1 + G + G ^ 2 * (k + 1) with hA
  set K := G * (n ^ k + k) + 1 with hK
  have hX : 1 ≤ n ^ k := Nat.one_le_pow _ _ (by omega)
  have step2 : 1 + G * K ≤ n ^ (A + k) := by
    have h1 : A + 1 ≤ 2 ^ A := Nat.lt_two_pow_self
    have h2 : 2 ^ A ≤ n ^ A := Nat.pow_le_pow_left hn A
    have h3 : 1 + G * K ≤ A * n ^ k := by
      rw [hA, hK]
      nlinarith [Nat.mul_le_mul_left G hX, Nat.mul_le_mul_left (G ^ 2 * k) hX]
    calc 1 + G * K ≤ A * n ^ k := h3
      _ ≤ n ^ A * n ^ k := Nat.mul_le_mul_right _ (by omega)
      _ = n ^ (A + k) := (pow_add n A k).symm
  have step1 : 1 + 4 * (K : ℝ) / g ≤ ((n ^ (A + k) : ℕ) : ℝ) := by
    have : 4 * (K : ℝ) / g = 4 / g * K := by ring
    have le : 4 / g * (K : ℝ) ≤ G * K := mul_le_mul_of_nonneg_right hG (Nat.cast_nonneg K)
    have cast : ((1 + G * K : ℕ) : ℝ) ≤ ((n ^ (A + k) : ℕ) : ℝ) := Nat.cast_le.mpr step2
    push_cast at cast ⊢
    linarith
  have pos : (0 : ℝ) < 1 + 4 * (K : ℝ) / g := by positivity
  have npos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have logn : Real.logb 2 n ≤ (Nat.log 2 n + 1 : ℕ) := by
    have lt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 n + 1) := by exact_mod_cast lt.le
    have m := Real.logb_le_logb_of_le (b := 2) (by norm_num) npos this
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at m
  have step4 : (A + k) * (Nat.log 2 n + 1) ≤ 2 ^ (A + k + Nat.log 2 (Nat.log 2 n) + 1) := by
    have a : A + k ≤ 2 ^ (A + k) := Nat.lt_two_pow_self.le
    have b : Nat.log 2 n + 1 ≤ 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) _
    calc (A + k) * (Nat.log 2 n + 1) ≤ 2 ^ (A + k) * 2 ^ (Nat.log 2 (Nat.log 2 n) + 1) :=
          Nat.mul_le_mul a b
      _ = 2 ^ (A + k + Nat.log 2 (Nat.log 2 n) + 1) := by rw [← pow_add]; congr 1
  calc Real.logb 2 (1 + 4 * (K : ℝ) / g)
      ≤ Real.logb 2 ((n ^ (A + k) : ℕ) : ℝ) := Real.logb_le_logb_of_le (by norm_num) pos step1
    _ = (A + k : ℕ) * Real.logb 2 n := by rw [Nat.cast_pow, Real.logb_pow]
    _ ≤ (A + k : ℕ) * (Nat.log 2 n + 1 : ℕ) := mul_le_mul_of_nonneg_left logn (Nat.cast_nonneg _)
    _ ≤ 2 ^ (A + k + Nat.log 2 (Nat.log 2 n) + 1) := by exact_mod_cast step4

/-- **Theorem 2, lower bound.** Let `s` be positive, at least of order
`log log n` and at most of order `log n`, and let `C` be large enough that
`C s(n) ≥ 2 log log n` eventually. Every machine that recognizes the
two-track language with error `ε < 1/2`, accepts members with probability
at least `1 - ε` on runs using at most `S(n)` work cells (Monte Carlo space),
and has expected running time at most `n ^ k + k` on members, satisfies
`s(n) ≤ c S(n)` at every sufficiently large length `n`. -/
theorem lang_space_lower_bound (s : ℕ → ℕ) (C : ℕ) (hC : 1 ≤ C) (spos : ∀ n, 1 ≤ s n)
    {n₁ : ℕ} (low : ∀ n ≥ n₁, 2 * Nat.log 2 (Nat.log 2 n) ≤ C * s n)
    {b : ℕ} (up : ∀ n, s n ≤ b * (Nat.log 2 n + 1))
    (M : WorkMachine Sym) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (k : ℕ) (S : ℕ → ℕ)
    (member : ∀ w ∈ Lang s C, ENNReal.ofReal (1 - ε) ≤
      M.outcomeLaw w (M.accepted w ∩ {ω | M.space w ω ≤ S w.length}))
    (nonmember : ∀ w, w ∉ Lang s C → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε)
    (time : ∀ w ∈ Lang s C, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k)) :
    ∃ c n₀ : ℕ, ∀ n ≥ n₀, s n ≤ c * S n := by
  have hg : 0 < 1 - 2 * ε := by linarith
  set G := ⌈4 / (1 - 2 * ε)⌉₊ with hGdef
  have hG : 4 / (1 - 2 * ε) ≤ G := Nat.le_ceil _
  set A := 1 + G + G ^ 2 * (k + 1) with hA
  set m := A + k + 6 with hm
  refine ⟨(b + 1) * (8 * M.rate + 2 * m + 1), max n₁ 3, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn3 : 3 ≤ n := (le_max_right _ _).trans hn
  obtain ⟨u, valid, ulen⟩ := Ruler.exists_valid n hn3
  have ell_pos : 1 ≤ ell s C n := by
    refine le_min (Nat.log_pos (by norm_num) (by omega)) ?_
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by have := spos n; omega))
  set h := 2 ^ (ell s C n - 1) with hh
  have two_h : 2 * h = 2 ^ ell s C n := by
    rw [hh, ← pow_succ']
    congr 1
    omega
  have le_n : 2 * h ≤ u.length := by
    rw [two_h, ulen]
    exact (Nat.pow_le_pow_right (by norm_num) (min_le_left _ _)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have len (x y : Fin h → Bool) : (pre u h x ++ suf u h y).length = n :=
    (word_length le_n x y).trans ulen
  have iff (x y : Fin h → Bool) : pre u h x ++ suf u h y ∈ Lang s C ↔ x = y :=
    mem_iff s C valid le_n (by rw [two_h, ulen]) x y
  have hS : 1 ≤ S n := by
    by_contra zero
    have z : S n = 0 := by omega
    have mem := member _ ((iff (fun _ => false) _).mpr rfl)
    rw [len, z] at mem
    have empty : M.accepted (pre u h (fun _ => false) ++ suf u h fun _ => false) ∩
        {ω | M.space (pre u h (fun _ => false) ++ suf u h fun _ => false) ω ≤ (0 : ℕ)} = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ le
      have : (1 : ℕ∞) ≤ (0 : ℕ) := (M.one_le_space _ ω).trans le
      simp at this
    rw [empty, measure_empty, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at mem
    linarith
  set K := G * (n ^ k + k) + 1 with hK
  have hTK : 4 * ((n : ℝ) ^ k + k) ≤ (1 - 2 * ε) * (K : ℕ) := by
    have gG : 4 ≤ (1 - 2 * ε) * G := by
      have := mul_le_mul_of_nonneg_left hG hg.le
      rwa [mul_div_cancel₀ _ hg.ne'] at this
    have T0 : (0 : ℝ) ≤ (n : ℝ) ^ k + k := by positivity
    rw [hK]
    push_cast
    nlinarith
  have bound := M.fooling_space_law (S n) hS (pre u h) (suf u h) hε0 hε
    (T := (n : ℝ) ^ k + k) (by positivity) (K := K) (by omega) hTK (2 ^ (ell s C n - 1))
    (by simp [hh])
    (fun x => by have := time _ ((iff x x).mpr rfl); rwa [len] at this)
    (fun x => by have := member _ ((iff x x).mpr rfl); rwa [len] at this)
    (fun x y ne => nonmember _ (mt (iff x y).mp ne))
  have lb := log_bound hg G k n hG (by omega)
  rw [← hA, ← hK] at lb
  have chain : (2 : ℝ) ^ (ell s C n - 1) ≤
      2 ^ (2 * (M.rate * (S n + 1) + 2) + (A + k + Nat.log 2 (Nat.log 2 n) + 1)) := by
    rw [pow_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left lb (by positivity))
    exact_mod_cast bound
  have expo := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp chain
  have lowe := low n hn1
  have LLle : 2 * Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n := by
    have a : 2 ^ Nat.log 2 (Nat.log 2 n) ≤ Nat.log 2 n ∨ Nat.log 2 n = 0 := by
      by_cases z : Nat.log 2 n = 0
      · exact Or.inr z
      · exact Or.inl (Nat.pow_log_le_self 2 z)
    have b2 : ∀ x : ℕ, 2 * x ≤ 2 ^ x := by
      intro x
      induction x with
      | zero => simp
      | succ x ih => rw [pow_succ]; have := Nat.one_le_two_pow (n := x); omega
    rcases a with a | a
    · exact (b2 _).trans a
    · simp [a]
  have ell_ge : 2 * Nat.log 2 (Nat.log 2 n) ≤ ell s C n := by
    rw [ell]
    exact le_min LLle lowe
  generalize hR : M.rate * (S n + 1) = R at expo
  have ell_le : ell s C n ≤ 4 * R + 2 * m := by omega
  have s_le : s n ≤ (b + 1) * (ell s C n + 1) := by
    rcases le_total (Nat.log 2 n) (C * s n) with c | c
    · rw [ell, min_eq_left c]
      exact (up n).trans (Nat.mul_le_mul_right _ (by omega))
    · rw [ell, min_eq_right c]
      calc s n ≤ C * s n := Nat.le_mul_of_pos_left _ (by omega)
        _ ≤ (b + 1) * (C * s n + 1) := by nlinarith
  calc s n ≤ (b + 1) * (ell s C n + 1) := s_le
    _ ≤ (b + 1) * (4 * R + 2 * m + 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ (b + 1) * ((8 * M.rate + 2 * m + 1) * S n) := by
        refine Nat.mul_le_mul_left _ ?_
        rw [← hR]
        nlinarith
    _ = (b + 1) * (8 * M.rate + 2 * m + 1) * S n := by ring

/-! ## Expected peak space -/

open ENNReal in
/-- Markov's inequality for the space used. -/
theorem space_markov {α : Type} [Fintype α] (M : WorkMachine α) (w : List α) (cap : ℕ) :
    ((cap + 1 : ℕ) : ℝ≥0∞) * M.outcomeLaw w {ω | ¬M.space w ω ≤ cap} ≤
      ∫⁻ ω, (M.space w ω : ℝ≥0∞) ∂M.outcomeLaw w := by
  have ms : MeasurableSet {ω | ¬M.space w ω ≤ cap} := (M.measurableSet_space_le w cap).compl
  rw [← lintegral_indicator_const ms]
  refine lintegral_mono fun ω => ?_
  by_cases hω : ω ∈ {ω | ¬M.space w ω ≤ (cap : ℕ∞)}
  · rw [Set.indicator_of_mem hω]
    have lt : (cap : ℕ∞) < M.space w ω := lt_of_not_ge hω
    have le : ((cap + 1 : ℕ) : ℕ∞) ≤ M.space w ω := by
      have := Order.add_one_le_of_lt lt
      exact_mod_cast this
    calc ((cap + 1 : ℕ) : ℝ≥0∞) = (((cap + 1 : ℕ) : ℕ∞) : ℝ≥0∞) := by simp
      _ ≤ _ := ENat.toENNReal_le.mpr le
  · rw [Set.indicator_of_notMem hω]
    exact zero_le

open ENNReal in
/-- Bounded error and bounded expected space give Monte Carlo space, at the
cost of a quarter of the gap. -/
theorem accepted_within_of_expected {α : Type} [Fintype α] (M : WorkMachine α) (w : List α)
    {ε g E : ℝ} (hg : 0 < g) (cap : ℕ) (hcap : E ≤ g / 4 * (cap + 1))
    (acc : ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w))
    (esp : ∫⁻ ω, (M.space w ω : ℝ≥0∞) ∂M.outcomeLaw w ≤ ENNReal.ofReal E) :
    ENNReal.ofReal (1 - ε - g / 4) ≤
      M.outcomeLaw w (M.accepted w ∩ {ω | M.space w ω ≤ cap}) := by
  have c0 : ((cap + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by simp
  have ctop : ((cap + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have bad : M.outcomeLaw w {ω | ¬M.space w ω ≤ cap} ≤ ENNReal.ofReal (g / 4) := by
    have h := (M.space_markov w cap).trans (esp.trans (ENNReal.ofReal_le_ofReal hcap))
    rw [ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (g / 4))] at h
    have cast : ENNReal.ofReal ((cap : ℝ) + 1) = ((cap + 1 : ℕ) : ℝ≥0∞) := by
      rw [← Nat.cast_add_one, ENNReal.ofReal_natCast]
    rw [cast] at h
    exact (ENNReal.mul_le_mul_iff_right c0 ctop).mp h
  have cover : M.accepted w ⊆
      (M.accepted w ∩ {ω | M.space w ω ≤ cap}) ∪ {ω | ¬M.space w ω ≤ cap} := by
    intro ω hω
    by_cases le : M.space w ω ≤ cap
    · exact Or.inl ⟨hω, le⟩
    · exact Or.inr le
  have total := acc.trans ((measure_mono cover).trans (measure_union_le _ _))
  rw [ENNReal.ofReal_sub _ (by positivity)]
  exact tsub_le_iff_right.mpr (total.trans (add_le_add_right bad _))

/-- **Theorem 2, lower bound for expected peak space.** As
`lang_space_lower_bound`, but members are only required to be accepted with
probability at least `1 - ε`, and the expected number of work cells used on
members of length `n` is at most `E n`. Then `s(n) ≤ c ⌈4 E(n) / (1 - 2 ε)⌉`
at every sufficiently large length. -/
theorem lang_expected_space_lower_bound (s : ℕ → ℕ) (C : ℕ) (hC : 1 ≤ C) (spos : ∀ n, 1 ≤ s n)
    {n₁ : ℕ} (low : ∀ n ≥ n₁, 2 * Nat.log 2 (Nat.log 2 n) ≤ C * s n)
    {b : ℕ} (up : ∀ n, s n ≤ b * (Nat.log 2 n + 1))
    (M : WorkMachine Sym) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1 / 2) (k : ℕ) (E : ℕ → ℝ)
    (member : ∀ w ∈ Lang s C, ENNReal.ofReal (1 - ε) ≤ M.outcomeLaw w (M.accepted w))
    (nonmember : ∀ w, w ∉ Lang s C → M.outcomeLaw w (M.accepted w) ≤ ENNReal.ofReal ε)
    (time : ∀ w ∈ Lang s C, M.expectedTime w ≤ ENNReal.ofReal ((w.length : ℝ) ^ k + k))
    (espace : ∀ w ∈ Lang s C,
      ∫⁻ ω, (M.space w ω : ENNReal) ∂M.outcomeLaw w ≤ ENNReal.ofReal (E w.length)) :
    ∃ c n₀ : ℕ, ∀ n ≥ n₀, s n ≤ c * ⌈4 * E n / (1 - 2 * ε)⌉₊ := by
  have hg : 0 < 1 - 2 * ε := by linarith
  refine lang_space_lower_bound s C hC spos low up M (ε := ε + (1 - 2 * ε) / 4) (by linarith)
    (by linarith) k (fun n => ⌈4 * E n / (1 - 2 * ε)⌉₊) (fun w hw => ?_)
    (fun w hw => (nonmember w hw).trans (ENNReal.ofReal_le_ofReal (by linarith))) time
  have hcap : E w.length ≤ (1 - 2 * ε) / 4 * ((⌈4 * E w.length / (1 - 2 * ε)⌉₊ : ℝ) + 1) := by
    have ceil := Nat.le_ceil (4 * E w.length / (1 - 2 * ε))
    have : E w.length = (1 - 2 * ε) / 4 * (4 * E w.length / (1 - 2 * ε)) := by field_simp
    nlinarith
  have := M.accepted_within_of_expected w hg _ hcap (member w hw) (espace w hw)
  rwa [show 1 - ε - (1 - 2 * ε) / 4 = 1 - (ε + (1 - 2 * ε) / 4) by ring] at this

end WorkMachine
end
end QuantumSpaceGap
