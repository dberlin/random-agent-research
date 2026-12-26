module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

@[expose] public section

/-!
# Core Formalized Lemmas for RAM Las Vegas Time Hierarchies with Advice (`PEER30`)

This file formalizes the core probabilistic, combinatorial, diagonalization, and
resource-accounting lemmas underlying our paper `PEER30`:

1. **Abstract Zero-Error Markov Truncation Equivalence**
   (`zptime_markov_exists_tape`, `zptime_markov_exists_tape_exact`,
    `zptime_yes_exists_tape`, `zptime_no_all_tapes`, `zptime_iff_exists_trunc`).
2. **Word-Packing & Input-Length Fit for `000165` Speedup**
   (`bit_packing_word_count`, `speedup_input_range`).
3. **Abstract Žák Delayed-Diagonalization Contradiction**
   (`zak_delayed_diag_contradiction`).
4. **Žák Interval Transcript Fit**
   (`zak_transcript_fits_word`).
5. **Abstract 3-Step `ZPTIME` Collapse Contradiction**
   (`zptime_collapse_exists_witness`, `zptime_collapse_contradiction`).
6. **Advice Budget Accounting for Theorems A2 & A3**
   (`advice_prefix_fit`, `advice_two_stage_sum`, `advice_sublinear_two_stage_sum`).
7. **Trie Address Space Bound**
   (`trie_cells_fit_4lambda`, `trie_nodes_times_width_fit`).
-/

namespace RamLasVegasAdvice

open Finset BigOperators

/-! ## Section 1: Abstract Zero-Error Markov Truncation Equivalence -/

section ZPTimeMarkov

/-- Finite-sum Markov inequality for natural-division expectation:
if `N > 0`, `B > 0`, and `(∑ r : Fin N, T r) / N ≤ B / 2`, then there exists
a random tape `r : Fin N` with `T r ≤ B`. -/
theorem zptime_markov_exists_tape {N B : ℕ} (hN : 0 < N) (_hB : 0 < B)
    (T : Fin N → ℕ) (hAvg : (∑ r : Fin N, T r) / N ≤ B / 2) :
    ∃ r : Fin N, T r ≤ B := by
  by_contra hAll
  push Not at hAll
  have hLower : ∀ r : Fin N, B / 2 + 1 ≤ T r := fun r => by
    have hgt := hAll r
    omega
  have hSum : (B / 2 + 1) * N ≤ ∑ r : Fin N, T r := by
    calc
      (B / 2 + 1) * N = ∑ _r : Fin N, (B / 2 + 1) := by
        simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ r : Fin N, T r := Finset.sum_le_sum (fun r _ => hLower r)
  have hDiv : B / 2 + 1 ≤ (∑ r : Fin N, T r) / N := by
    rwa [Nat.le_div_iff_mul_le hN]
  omega

/-- Exact-product Markov inequality: if `N > 0` and `2 * (∑ r : Fin N, T r) ≤ B * N`,
then there exists a random tape `r : Fin N` with `T r ≤ B`. -/
theorem zptime_markov_exists_tape_exact {N B : ℕ} (hN : 0 < N)
    (T : Fin N → ℕ) (hAvg : 2 * (∑ r : Fin N, T r) ≤ B * N) :
    ∃ r : Fin N, T r ≤ B := by
  by_contra hAll
  push Not at hAll
  have hSum : (B + 1) * N ≤ ∑ r : Fin N, T r := by
    calc
      (B + 1) * N = ∑ _r : Fin N, (B + 1) := by
        simp [Finset.sum_const, Nat.mul_comm]
      _ ≤ ∑ r : Fin N, T r := Finset.sum_le_sum (fun r _ => hAll r)
  have hMul : 2 * ((B + 1) * N) ≤ B * N := le_trans (Nat.mul_le_mul_left 2 hSum) hAvg
  nlinarith

/-- For a zero-error (Las Vegas) machine with expected runtime `≤ B / 2` (`B > 0`),
if the true answer `ans = true`, there exists a tape `r` terminating in `≤ B` steps
with `out r = true`. -/
theorem zptime_yes_exists_tape {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    (T : Fin N → ℕ) (out : Fin N → Bool) (ans : Bool)
    (hZeroErr : ∀ r : Fin N, out r = ans)
    (hAvg : (∑ r : Fin N, T r) / N ≤ B / 2)
    (hTrue : ans = true) :
    ∃ r : Fin N, T r ≤ B ∧ out r = true := by
  obtain ⟨r, hr⟩ := zptime_markov_exists_tape hN hB T hAvg
  exact ⟨r, hr, by rw [hZeroErr r, hTrue]⟩

/-- For a zero-error (Las Vegas) machine, if the true answer `ans = false`, then
no tape `r` can terminate in `≤ B` steps with `out r = true`. -/
theorem zptime_no_all_tapes {N B : ℕ}
    (T : Fin N → ℕ) (out : Fin N → Bool) (ans : Bool)
    (hZeroErr : ∀ r : Fin N, out r = ans)
    (hFalse : ans = false) :
    ∀ r : Fin N, ¬ (T r ≤ B ∧ out r = true) := by
  intro r ⟨_, hout⟩
  rw [hZeroErr r, hFalse] at hout
  exact Bool.false_ne_true hout

/-- Exact truncation equivalence for a zero-error machine with expected runtime `≤ B / 2`:
both `ans = true` and `ans = false` are equivalent to the existence of a tape halting
within `B` steps with that output. -/
theorem zptime_iff_exists_trunc {N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    (T : Fin N → ℕ) (out : Fin N → Bool) (ans : Bool)
    (hZeroErr : ∀ r : Fin N, out r = ans)
    (hAvg : (∑ r : Fin N, T r) / N ≤ B / 2) :
    (ans = true ↔ ∃ r : Fin N, T r ≤ B ∧ out r = true) ∧
    (ans = false ↔ ∃ r : Fin N, T r ≤ B ∧ out r = false) := by
  constructor
  · constructor
    · exact zptime_yes_exists_tape hN hB T out ans hZeroErr hAvg
    · rintro ⟨r, _, hout⟩
      rwa [hZeroErr r] at hout
  · constructor
    · intro hFalse
      obtain ⟨r, hr⟩ := zptime_markov_exists_tape hN hB T hAvg
      exact ⟨r, hr, by rw [hZeroErr r, hFalse]⟩
    · rintro ⟨r, _, hout⟩
      rwa [hZeroErr r] at hout

end ZPTimeMarkov

/-! ## Section 2: Word-Packing & Input-Length Fit -/

section WordPacking

/-- Packing `t` random bits into `b`-bit words (`b ≥ 1`) requires `r₀ = ⌈t / b⌉` words,
whose total bit capacity `r₀ * b` satisfies `t ≤ r₀ * b < t + b`. -/
theorem bit_packing_word_count (t b : ℕ) (hb : 1 ≤ b) :
    let r₀ := (t + b - 1) / b
    t ≤ r₀ * b ∧ r₀ * b < t + b := by
  dsimp only
  have hpos : 0 < b := hb
  have hmod : (t + b - 1) % b < b := Nat.mod_lt _ hpos
  have hdiv : ((t + b - 1) / b) * b + (t + b - 1) % b = t + b - 1 := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod (t + b - 1) b
  constructor <;> omega

/-- Input-length range check for `000165` Theorem 2 (`d = 2`):
when `n ≥ 2`, `2 ≤ b ≤ n`, `t ≥ n^2`, `r₀ = ⌈t / b⌉`, and `n'' = 1 + r₀`,
we have `n'' ≤ t ≤ (n'')^2`. -/
theorem speedup_input_range (n t b : ℕ) (hn : 2 ≤ n) (hb2 : 2 ≤ b) (hbn : b ≤ n)
    (ht : n ^ 2 ≤ t) :
    let r₀ := (t + b - 1) / b
    let n'' := 1 + r₀
    n'' ≤ t ∧ t ≤ n'' ^ 2 := by
  dsimp only
  set r₀ := (t + b - 1) / b
  have hpack := bit_packing_word_count t b (by omega)
  have h1 : t ≤ r₀ * b := hpack.1
  have h2 : r₀ * b < t + b := hpack.2
  have ht2 : 2 ≤ t := by nlinarith
  constructor
  · by_cases htb : t ≤ b
    · have hr0 : r₀ ≤ 1 := by
        rw [Nat.div_le_iff_le_mul_add_pred (by omega : 0 < b)]
        omega
      omega
    · have h2r0 : 2 * r₀ ≤ r₀ * b := by nlinarith
      omega
  · have hrn : t ≤ r₀ * n := le_trans h1 (Nat.mul_le_mul_left r₀ hbn)
    have hsq : t * n ^ 2 ≤ (r₀ * n) ^ 2 := by
      calc
        t * n ^ 2 ≤ t * t := Nat.mul_le_mul_left t ht
        _ ≤ (r₀ * n) * (r₀ * n) := Nat.mul_le_mul hrn hrn
        _ = (r₀ * n) ^ 2 := by ring
    have hr0sq : t ≤ r₀ ^ 2 := by
      have hpos : 0 < n ^ 2 := by positivity
      have hmul : t * n ^ 2 ≤ r₀ ^ 2 * n ^ 2 := by
        calc
          t * n ^ 2 ≤ (r₀ * n) ^ 2 := hsq
          _ = r₀ ^ 2 * n ^ 2 := by ring
      exact Nat.le_of_mul_le_mul_right hmul hpos
    nlinarith

end WordPacking

/-! ## Section 3: Abstract Žák Delayed-Diagonalization Contradiction -/

section ZakDiagonalization

/-- Finite-interval Žák delayed-diagonalization contradiction:
on an interval `[a, b]` (`a < b`), if `L` agrees with the shifted predictor `M (n + 1)`
for every `n ∈ [a, b - 1]` and flips `M a` at `b` (`L b = !(M a)`), then `L` cannot agree
with `M` on all `n ∈ [a, b]`. -/
theorem zak_delayed_diag_contradiction (L M : ℕ → Bool) (a b : ℕ) (hab : a < b)
    (hShift : ∀ n, a ≤ n → n < b → L n = M (n + 1))
    (hFlip : L b = !(M a)) :
    ¬ (∀ n, a ≤ n → n ≤ b → L n = M n) := by
  intro hEq
  have hConst : ∀ k, a + k ≤ b → M (a + k) = M a := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have hlt : a + k < b := by omega
      have h1 : L (a + k) = M (a + k + 1) := hShift (a + k) (by omega) hlt
      have h2 : L (a + k) = M (a + k) := hEq (a + k) (by omega) (by omega)
      have h3 : M (a + k) = M a := ih (by omega)
      calc
        M (a + (k + 1)) = M (a + k + 1) := by ring_nf
        _ = L (a + k) := h1.symm
        _ = M (a + k) := h2
        _ = M a := h3
  have hMb : M b = M a := by
    have h := hConst (b - a) (by omega)
    have hba : a + (b - a) = b := by omega
    rwa [hba] at h
  have hLb : L b = M b := hEq b (le_of_lt hab) le_rfl
  rw [hLb, hMb] at hFlip
  cases hMa : M a <;> simp [hMa] at hFlip

end ZakDiagonalization

/-! ## Section 4: Žák Interval Transcript Fit -/

section ZakTranscriptFit

/-- For `N = 2^(a^4)`, whenever the total nondeterministic guess transcript length
`c * lam * T` is strictly less than `a^4`, enumerating all `2^(c * lam * T)` transcripts
takes strictly fewer than `N` steps. -/
theorem zak_transcript_fits_word (a c lam T : ℕ) (h : c * lam * T < a ^ 4) :
    2 ^ (c * lam * T) < 2 ^ (a ^ 4) :=
  Nat.pow_lt_pow_right (by omega : 1 < 2) h

end ZakTranscriptFit

/-! ## Section 5: Abstract 3-Step `ZPTIME` Collapse Contradiction -/

section ZPTimeCollapse

/-- Abstract Steps 1–3 of Theorem A1:
if `L` has a zero-error machine `M₀` with expected time `≤ t / 2`, speedup produces a
deterministic verifier `V` characterizing truncated acceptance of `M₀`, and the
complement-of-universal witness language `W₁(x, R, y) ↔ ∃ u, V x R y u = false`
has a zero-error machine `M₁` with expected time `≤ B₁ / 2`, then `L x = true` is
equivalent to a single existential witness `(R, y, r₁)` where `M₁` halts in `≤ B₁`
steps and outputs `false`. -/
theorem zptime_collapse_exists_witness
    {α β γ : Type*} {N₀ N₁ t B₁ : ℕ}
    (hN₀ : 0 < N₀) (ht : 0 < t) (hN₁ : 0 < N₁) (hB₁ : 0 < B₁)
    (L : α → Bool)
    (T₀ : α → Fin N₀ → ℕ) (out₀ : α → Fin N₀ → Bool)
    (hZero₀ : ∀ x r, out₀ x r = L x)
    (hAvg₀ : ∀ x, (∑ r : Fin N₀, T₀ x r) / N₀ ≤ t / 2)
    (V : α → Fin N₀ → β → γ → Bool)
    (hSpeedup : ∀ x R, (T₀ x R ≤ t ∧ out₀ x R = true) ↔ ∃ y : β, ∀ u : γ, V x R y u = true)
    (W₁ : α → Fin N₀ → β → Bool)
    (hW₁ : ∀ x R y, W₁ x R y = true ↔ ∃ u : γ, V x R y u = false)
    (T₁ : α → Fin N₀ → β → Fin N₁ → ℕ) (out₁ : α → Fin N₀ → β → Fin N₁ → Bool)
    (hZero₁ : ∀ x R y r₁, out₁ x R y r₁ = W₁ x R y)
    (hAvg₁ : ∀ x R y, (∑ r₁ : Fin N₁, T₁ x R y r₁) / N₁ ≤ B₁ / 2) :
    ∀ x : α,
      L x = true ↔
        ∃ (R : Fin N₀) (y : β) (r₁ : Fin N₁),
          T₁ x R y r₁ ≤ B₁ ∧ out₁ x R y r₁ = false := by
  intro x
  have hStep1 : L x = true ↔ ∃ R : Fin N₀, T₀ x R ≤ t ∧ out₀ x R = true :=
    (zptime_iff_exists_trunc hN₀ ht (T₀ x) (out₀ x) (L x) (hZero₀ x) (hAvg₀ x)).1
  rw [hStep1]
  constructor
  · rintro ⟨R, hR⟩
    obtain ⟨y, hy⟩ := (hSpeedup x R).1 hR
    have hWFalse : W₁ x R y = false := by
      cases hW : W₁ x R y
      · rfl
      · obtain ⟨u, hu⟩ := (hW₁ x R y).1 hW
        have htrue := hy u
        rw [htrue] at hu
        exact False.elim (Bool.noConfusion hu)
    obtain ⟨r₁, hr₁⟩ :=
      (zptime_iff_exists_trunc hN₁ hB₁ (T₁ x R y) (out₁ x R y) (W₁ x R y)
        (hZero₁ x R y) (hAvg₁ x R y)).2.1 hWFalse
    exact ⟨R, y, r₁, hr₁⟩
  · rintro ⟨R, y, r₁, hr₁⟩
    have hWFalse : W₁ x R y = false :=
      (zptime_iff_exists_trunc hN₁ hB₁ (T₁ x R y) (out₁ x R y) (W₁ x R y)
        (hZero₁ x R y) (hAvg₁ x R y)).2.2 ⟨r₁, hr₁⟩
    have hy : ∀ u : γ, V x R y u = true := by
      intro u
      cases hV : V x R y u
      · have hWTrue : W₁ x R y = true := (hW₁ x R y).2 ⟨u, hV⟩
        rw [hWFalse] at hWTrue
        exact False.elim (Bool.false_ne_true hWTrue)
      · rfl
    exact ⟨R, (hSpeedup x R).2 ⟨y, hy⟩⟩

/-- Full abstract contradiction combining the 3-step `ZPTIME` collapse with
Žák delayed diagonalization on `[a, b]`: if a diagonalizing language `L : ℕ → Bool`
shifts and flips the collapsed nondeterministic predicate `M_nd` on `[a, b]`,
the collapse assumptions are inconsistent. -/
theorem zptime_collapse_contradiction
    {β γ : Type*} {N₀ N₁ t B₁ a b : ℕ}
    (hab : a < b)
    (hN₀ : 0 < N₀) (ht : 0 < t) (hN₁ : 0 < N₁) (hB₁ : 0 < B₁)
    (L M_nd : ℕ → Bool)
    (T₀ : ℕ → Fin N₀ → ℕ) (out₀ : ℕ → Fin N₀ → Bool)
    (hZero₀ : ∀ n r, out₀ n r = L n)
    (hAvg₀ : ∀ n, (∑ r : Fin N₀, T₀ n r) / N₀ ≤ t / 2)
    (V : ℕ → Fin N₀ → β → γ → Bool)
    (hSpeedup : ∀ n R, (T₀ n R ≤ t ∧ out₀ n R = true) ↔ ∃ y : β, ∀ u : γ, V n R y u = true)
    (W₁ : ℕ → Fin N₀ → β → Bool)
    (hW₁ : ∀ n R y, W₁ n R y = true ↔ ∃ u : γ, V n R y u = false)
    (T₁ : ℕ → Fin N₀ → β → Fin N₁ → ℕ) (out₁ : ℕ → Fin N₀ → β → Fin N₁ → Bool)
    (hZero₁ : ∀ n R y r₁, out₁ n R y r₁ = W₁ n R y)
    (hAvg₁ : ∀ n R y, (∑ r₁ : Fin N₁, T₁ n R y r₁) / N₁ ≤ B₁ / 2)
    (hSim : ∀ n, a ≤ n → n ≤ b →
      (M_nd n = true ↔
        ∃ (R : Fin N₀) (y : β) (r₁ : Fin N₁),
          T₁ n R y r₁ ≤ B₁ ∧ out₁ n R y r₁ = false))
    (hShift : ∀ n, a ≤ n → n < b → L n = M_nd (n + 1))
    (hFlip : L b = !(M_nd a)) :
    False := by
  have hCol := zptime_collapse_exists_witness hN₀ ht hN₁ hB₁ L T₀ out₀ hZero₀ hAvg₀
    V hSpeedup W₁ hW₁ T₁ out₁ hZero₁ hAvg₁
  have hAgree : ∀ n, a ≤ n → n ≤ b → L n = M_nd n := by
    intro n ha hb
    have hiff : L n = true ↔ M_nd n = true := (hCol n).trans (hSim n ha hb).symm
    cases hL : L n <;> cases hM : M_nd n <;> simp_all
  exact zak_delayed_diag_contradiction L M_nd a b hab hShift hFlip hAgree

end ZPTimeCollapse

/-! ## Section 6: Advice Budget Accounting for Theorems A2 & A3 -/

section AdviceBudget

/-- Encoding `a` advice words of bit-width `c * lam` into base-`2^b` digits
(where `lam ≤ 2 * b`, as for `b = ⌊log₂ n⌋` and `lam = ⌈log₂ n⌉ + 1`) uses at most
`2 * c * a` digits, and whenever `descLen + 2 * c * a ≤ n`, the encoded prefix
`(M, α)` fits inside `n` input words. -/
theorem advice_prefix_fit (a c lam b descLen n : ℕ)
    (hLam : lam ≤ 2 * b) (hFit : descLen + 2 * c * a ≤ n) :
    a * (c * lam) ≤ (2 * c * a) * b ∧ descLen + 2 * c * a ≤ n := by
  refine ⟨?_, hFit⟩
  calc
    a * (c * lam) ≤ a * (c * (2 * b)) :=
      Nat.mul_le_mul_left a (Nat.mul_le_mul_left c hLam)
    _ = (2 * c * a) * b := by ring

/-- Two-stage linear advice budget sum (Theorem A2):
if `|α₁| ≤ ε n / 2` and `|α₂| ≤ ε n / 2`, then `|α₁| + |α₂| ≤ ε n`. -/
theorem advice_two_stage_sum {a₁ a₂ ε n : ℝ}
    (h1 : a₁ ≤ ε * n / 2) (h2 : a₂ ≤ ε * n / 2) :
    a₁ + a₂ ≤ ε * n := by
  linarith

/-- Two-stage sublinear advice budget sum (Theorem A3):
for an advice bound `a(m) ≤ δ m / √g` with `g ≥ 1`, evaluated at `m₁ = C₁ n`
and `m₂ = C₂ n √g`, the combined advice satisfies `a₁ + a₂ ≤ δ (C₁ + C₂) n`. -/
theorem advice_sublinear_two_stage_sum {a₁ a₂ δ C₁ C₂ n g : ℝ}
    (hδ : 0 ≤ δ) (hC₁ : 0 ≤ C₁) (hn : 0 ≤ n) (hg : 1 ≤ g)
    (h1 : a₁ ≤ δ * (C₁ * n) / Real.sqrt g)
    (h2 : a₂ ≤ δ * (C₂ * n * Real.sqrt g) / Real.sqrt g) :
    a₁ + a₂ ≤ δ * (C₁ + C₂) * n := by
  have hsqrt_ge1 : 1 ≤ Real.sqrt g := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt hg
  have hsqrt_pos : 0 < Real.sqrt g := lt_of_lt_of_le zero_lt_one hsqrt_ge1
  have h1' : a₁ ≤ δ * C₁ * n := by
    have hnum : 0 ≤ δ * (C₁ * n) := by positivity
    have hdiv : δ * (C₁ * n) / Real.sqrt g ≤ δ * (C₁ * n) :=
      div_le_self hnum hsqrt_ge1
    linarith
  have h2' : a₂ ≤ δ * C₂ * n := by
    have hcancel : δ * (C₂ * n * Real.sqrt g) / Real.sqrt g = δ * C₂ * n := by
      have hne : Real.sqrt g ≠ 0 := ne_of_gt hsqrt_pos
      field_simp [hne]
    linarith
  linarith

end AdviceBudget

/-! ## Section 7: Trie Address Space Bound -/

section TrieAddressSpace

/-- If `n ≥ 2` and `n < 2^lam`, then `2 * n^3 < 2^(4 * lam)`. -/
theorem trie_cells_fit_4lambda (n lam : ℕ) (hn : 2 ≤ n) (hlam : n < 2 ^ lam) :
    2 * n ^ 3 < 2 ^ (4 * lam) := by
  have h1 : 2 * n ^ 3 ≤ n ^ 4 := by
    calc
      2 * n ^ 3 ≤ n * n ^ 3 := Nat.mul_le_mul_right (n ^ 3) hn
      _ = n ^ 4 := by ring
  have h2 : n ^ 4 < (2 ^ lam) ^ 4 := Nat.pow_lt_pow_left hlam (by omega)
  have h3 : (2 ^ lam) ^ 4 = 2 ^ (4 * lam) := by
    rw [← Nat.pow_mul, Nat.mul_comm]
  omega

/-- Consequence for the universal simulator `U_nd`: up to `n^2` trie nodes, each of
branching width `2^lam ≤ 2n`, occupy strictly fewer than `2^(4 * lam)` memory cells. -/
theorem trie_nodes_times_width_fit (n lam : ℕ) (hn : 2 ≤ n)
    (hlam_lo : n < 2 ^ lam) (hlam_hi : 2 ^ lam ≤ 2 * n) :
    n ^ 2 * 2 ^ lam < 2 ^ (4 * lam) := by
  have h1 : n ^ 2 * 2 ^ lam ≤ 2 * n ^ 3 := by
    calc
      n ^ 2 * 2 ^ lam ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left (n ^ 2) hlam_hi
      _ = 2 * n ^ 3 := by ring
  exact lt_of_le_of_lt h1 (trie_cells_fit_4lambda n lam hn hlam_lo)

end TrieAddressSpace

end RamLasVegasAdvice
