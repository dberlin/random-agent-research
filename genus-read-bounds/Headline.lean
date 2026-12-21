import Mathlib
import Arith
import Collision
import Compiler

/-!
# Headline: literal reads versus genus for constant-width layered circuits
-/

namespace GenusReadBounds

open Real

/-- For a fixed row `r`, the literal vertices of the row are partitioned by the letter they
test. -/
private lemma card_letter_sum {Γ : Type} {n w : ℕ} (C : LCircuit Γ n w) (r : ℕ) :
    ∑ j : Fin n, (Finset.univ.filter fun i : Fin w => (C.gate r i).letter = some j).card
      = (Finset.univ.filter fun i : Fin w => ((C.gate r i).letter).isSome).card := by
  simp only [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : (C.gate r i).letter with
  | none => simp
  | some j => simp

/-- The literal occurrences in the first `D ≤ depth` rows, summed over all letters, are at
most the total number of literal occurrences. -/
private lemma sum_litsSeg_le_litCount {Γ : Type} {n w : ℕ} (C : LCircuit Γ n w) (D : ℕ)
    (hD : D ≤ C.depth) : ∑ j : Fin n, C.litsSeg 0 D j ≤ C.litCount := by
  unfold LCircuit.litsSeg LCircuit.litCount
  rw [Finset.sum_comm]
  simp only [card_letter_sum]
  apply Finset.sum_le_sum_of_subset
  intro r hr
  simp only [Finset.mem_Ico, Finset.mem_range] at hr ⊢
  omega

/-- Counting: the letters read more than `k` times contribute at least `k + 1` reads each. -/
private lemma count_bound {n : ℕ} (d : Fin n → ℕ) (k : ℕ) :
    (k + 1) * (n - (Finset.univ.filter fun j : Fin n => d j ≤ k).card) ≤ ∑ j, d j := by
  have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun j => d j ≤ k)
  rw [Finset.card_univ, Fintype.card_fin] at h1
  have h2 := Finset.card_nsmul_le_sum (Finset.univ.filter fun j : Fin n => ¬ d j ≤ k) d (k + 1)
    (by intro j hj; rw [Finset.mem_filter] at hj; omega)
  have h3 : ∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ d j ≤ k), d j ≤ ∑ j, d j :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  rw [smul_eq_mul] at h2
  have h4 : n - (Finset.univ.filter fun j : Fin n => d j ≤ k).card
      = (Finset.univ.filter fun j : Fin n => ¬ d j ≤ k).card := by omega
  rw [h4, mul_comm]
  exact h2.trans h3

/-- **Headline theorem (P2-Proof §4, conditional on the two assumed facts).**

Fix the width `w`.  Assume `hT : GenusSuperadditive` (classical surface topology) and a planar
simulator `S : PlanarSimulator w` (P2-Proof §1; not machine-checked).  Then there are `c > 0`
and `n₀`, depending only on `w` and `S`, such that for every `n ≥ n₀`: if a vertex `(t, o)` of
a width-`w` layered AND/OR circuit `C` with constants and one-letter input tests (no other
negations) computes a nonconstant Boolean predicate `φ` of the ordered product of `n`
letters of `A₅`, then the number `L = C.litCount` of literal occurrences satisfies

`L ≥ c · n · min (log₂ log₂ n) (log₂ n / log₂ (g + 2))`,  `g = C.genus`. -/
theorem genus_read_lower_bound (w : ℕ) (hT : GenusSuperadditive) (S : PlanarSimulator w) :
    ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (C : LCircuit A5 n w) (t : ℕ) (o : Fin w) (φ : A5 → Bool),
        t < C.depth → (∃ g g', φ g ≠ φ g') →
        (∀ x : Fin n → A5, C.value x t o = φ (List.ofFn x).prod) →
        c * (n : ℝ) *
            min (logb 2 (logb 2 n)) (logb 2 n / logb 2 ((C.genus : ℝ) + 2))
          ≤ (C.litCount : ℝ) := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h2ne : (2 : ℝ) ≠ 1 := by norm_num
  have h12 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨hsolv, hcomp⟩ := compile hT S
  obtain ⟨B, D, hB, hD, hSB⟩ := stretch_bound (CompMonoid S) hsolv
  have hBR : (2 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hDR : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
  have hlogD : 0 < logb 2 (D : ℝ) := Real.logb_pos h12 (by linarith)
  refine ⟨min (1 / 4) (1 / (2 * logb 2 (D : ℝ))) / 2, ?_,
    max 4 ⌈(2 : ℝ) ^ (16 * (logb 2 (B : ℝ)) ^ 2)⌉₊, ?_⟩
  · exact div_pos (lt_min (by norm_num) (one_div_pos.mpr (mul_pos h2pos hlogD))) h2pos
  intro n hn C t o φ ht hφ hval
  have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hnceil : ⌈(2 : ℝ) ^ (16 * (logb 2 (B : ℝ)) ^ 2)⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hpow : (2 : ℝ) ^ (16 * (logb 2 (B : ℝ)) ^ 2) ≤ (n : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hnceil)
  have hnB : 16 * (logb 2 (B : ℝ)) ^ 2 ≤ logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (b := 2) h12 (Real.rpow_pos_of_pos h2pos _) hpow
    rwa [Real.logb_rpow h2pos h2ne] at h
  -- compile the first `t + 1` rows into `s ≤ g + 1` programs
  obtain ⟨s, prog, Δ, hs, hreads, hΔ⟩ := hcomp C (t + 1) (Nat.succ_le_of_lt ht)
  obtain ⟨hess, hN⟩ := hSB n s prog (fun ms => Δ ms (fun _ => false) o) φ hφ
    (fun x => (congrFun (hΔ x (fun _ => false)) o).trans (hval x))
  -- the total number of reads
  obtain ⟨L', hL'⟩ : ∃ L' : ℕ, L' = ∑ j : Fin n, ∑ σ, (prog σ).reads j := ⟨_, rfl⟩
  have hnL : n ≤ L' := by
    rw [hL']
    calc n = ∑ _j : Fin n, 1 := by simp
      _ ≤ ∑ j : Fin n, ∑ σ, (prog σ).reads j := Finset.sum_le_sum (fun j _ => hess j)
  have hLle : L' ≤ C.litCount := by
    have e : ∑ j : Fin n, ∑ σ, (prog σ).reads j = ∑ j : Fin n, C.litsSeg 0 (t + 1) j :=
      Finset.sum_congr rfl (fun j _ => hreads j)
    rw [hL', e]
    exact sum_litsSeg_le_litCount C (t + 1) (Nat.succ_le_of_lt ht)
  have hcount : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) + 1) * ((n : ℝ) - (B : ℝ) ^ ((D : ℝ) ^ k : ℝ) * ((s : ℝ) + 1) ^ k)
        ≤ (L' : ℝ) := by
    intro k hk
    have e : (B : ℝ) ^ ((D : ℝ) ^ k : ℝ) = (B : ℝ) ^ (D ^ k) := by
      have h := Real.rpow_natCast (B : ℝ) (D ^ k)
      rwa [Nat.cast_pow] at h
    rw [e]
    obtain ⟨N, hNdef⟩ : ∃ N : ℕ,
        N = (Finset.univ.filter fun j : Fin n => ∑ σ, (prog σ).reads j ≤ k).card := ⟨_, rfl⟩
    have hNk : N ≤ B ^ (D ^ k) * (s + 1) ^ k := by
      rw [hNdef]
      exact hN k hk
    have hc : (k + 1) * (n - N) ≤ L' := by
      rw [hNdef, hL']
      exact count_bound (fun j => ∑ σ, (prog σ).reads j) k
    have hNkR : (N : ℝ) ≤ (B : ℝ) ^ (D ^ k) * ((s : ℝ) + 1) ^ k := by exact_mod_cast hNk
    have hcR : ((k : ℝ) + 1) * ((n - N : ℕ) : ℝ) ≤ (L' : ℝ) := by exact_mod_cast hc
    have hsub : (n : ℝ) ≤ ((n - N : ℕ) : ℝ) + (N : ℝ) := by
      have h : n ≤ (n - N) + N := by omega
      exact_mod_cast h
    have hk0 : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (B : ℝ) ^ (D ^ k) * ((s : ℝ) + 1) ^ k := ⟨_, rfl⟩
    rw [← hX] at hNkR ⊢
    calc ((k : ℝ) + 1) * ((n : ℝ) - X)
        ≤ ((k : ℝ) + 1) * ((n - N : ℕ) : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ hk0
          linarith
      _ ≤ (L' : ℝ) := hcR
  have hfin := arith_bound (B : ℝ) (D : ℝ) hBR hDR n C.genus s L' hn4 hnB hs hnL hcount
  exact hfin.trans (by exact_mod_cast hLle)

/-- Real-arithmetic core of the corollary below: if `c · n · min (log₂ log₂ n) (log₂ n / log₂ (g+2))
≤ L ≤ lam · n` and `n > 2 ^ 2 ^ (lam / c)`, then `n ^ (c / lam) ≤ g + 2`. -/
private lemma rpow_le_genus_of_linear (c lam n g L : ℝ) (hc : 0 < c) (hlam : 0 < lam)
    (hn : 0 < n) (hbig : (2 : ℝ) ^ ((2 : ℝ) ^ (lam / c)) < n) (hg : 0 ≤ g)
    (h : c * n * min (logb 2 (logb 2 n)) (logb 2 n / logb 2 (g + 2)) ≤ L)
    (hL : L ≤ lam * n) : n ^ (c / lam) ≤ g + 2 := by
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hg2 : (0 : ℝ) < g + 2 := by linarith
  have hl : (2 : ℝ) ^ (lam / c) < logb 2 n := (Real.lt_logb_iff_rpow_lt h12 hn).mpr hbig
  have hlpos : 0 < logb 2 n := lt_trans (Real.rpow_pos_of_pos h2pos _) hl
  have hll : lam / c < logb 2 (logb 2 n) := (Real.lt_logb_iff_rpow_lt h12 hlpos).mpr hl
  have hlamlt : lam < c * logb 2 (logb 2 n) := (div_lt_iff₀' hc).mp hll
  have hG : 1 ≤ logb 2 (g + 2) := by
    rw [Real.le_logb_iff_rpow_le h12 hg2, Real.rpow_one]
    linarith
  have hGpos : 0 < logb 2 (g + 2) := lt_of_lt_of_le one_pos hG
  have hmin : c * min (logb 2 (logb 2 n)) (logb 2 n / logb 2 (g + 2)) ≤ lam := by
    refine le_of_mul_le_mul_right ?_ hn
    calc c * min (logb 2 (logb 2 n)) (logb 2 n / logb 2 (g + 2)) * n
        = c * n * min (logb 2 (logb 2 n)) (logb 2 n / logb 2 (g + 2)) := by ring
      _ ≤ lam * n := h.trans hL
  have hdiv : c * (logb 2 n / logb 2 (g + 2)) ≤ lam := by
    rcases le_total (logb 2 (logb 2 n)) (logb 2 n / logb 2 (g + 2)) with h1 | h1
    · rw [min_eq_left h1] at hmin
      linarith
    · rwa [min_eq_right h1] at hmin
  have hkey : c / lam * logb 2 n ≤ logb 2 (g + 2) := by
    have h1 : c * logb 2 n / logb 2 (g + 2) ≤ lam := by rwa [mul_div_assoc]
    have h2 : c * logb 2 n ≤ lam * logb 2 (g + 2) := (div_le_iff₀ hGpos).mp h1
    have h3 : c / lam * logb 2 n = c * logb 2 n / lam := by ring
    rw [h3, div_le_iff₀ hlam]
    linarith
  have hnpow : 0 < n ^ (c / lam) := Real.rpow_pos_of_pos hn _
  rw [← Real.logb_le_logb h12 hnpow hg2, Real.logb_rpow_eq_mul_logb_of_pos hn]
  exact hkey

/-- **Corollary (a linear literal count forces polynomial genus).**  Under the same two
assumed facts there is `c > 0` (depending only on `w` and `S`) such that for every `lam > 0`
and all sufficiently large `n`: a width-`w` layered circuit computing a nonconstant predicate
of the product of `n` letters of `A₅` with at most `lam · n` literal occurrences has genus
`g ≥ n ^ (c / lam) - 2`.  (This is the consequence of the headline bound itself; the sharper
exponent of P2-Proof §3, the "two-stretch link box", is not formalised.) -/
theorem linear_reads_force_polynomial_genus (w : ℕ) (hT : GenusSuperadditive)
    (S : PlanarSimulator w) :
    ∃ c : ℝ, 0 < c ∧ ∀ lam : ℝ, 0 < lam → ∃ n₁ : ℕ, ∀ n : ℕ, n₁ ≤ n →
      ∀ (C : LCircuit A5 n w) (t : ℕ) (o : Fin w) (φ : A5 → Bool),
        t < C.depth → (∃ g g', φ g ≠ φ g') →
        (∀ x : Fin n → A5, C.value x t o = φ (List.ofFn x).prod) →
        (C.litCount : ℝ) ≤ lam * (n : ℝ) →
        (n : ℝ) ^ (c / lam) ≤ (C.genus : ℝ) + 2 := by
  obtain ⟨c, hc, n₀, h⟩ := genus_read_lower_bound w hT S
  refine ⟨c, hc, fun lam hlam =>
    ⟨max (max n₀ 4) (⌈(2 : ℝ) ^ ((2 : ℝ) ^ (lam / c))⌉₊ + 1), ?_⟩⟩
  intro n hn C t o φ ht hφ hval hL
  have hn0 : n₀ ≤ n := le_trans (le_trans (le_max_left n₀ 4) (le_max_left _ _)) hn
  have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right n₀ 4) (le_max_left _ _)) hn
  have hceil : ⌈(2 : ℝ) ^ ((2 : ℝ) ^ (lam / c))⌉₊ < n :=
    lt_of_lt_of_le (Nat.lt_add_one _) (le_trans (le_max_right _ _) hn)
  have hbig : (2 : ℝ) ^ ((2 : ℝ) ^ (lam / c)) < (n : ℝ) := Nat.lt_of_ceil_lt hceil
  have hnpos : (0 : ℝ) < (n : ℝ) := by
    have h0 : 0 < n := by omega
    exact_mod_cast h0
  exact rpow_le_genus_of_linear c lam (n : ℝ) (C.genus : ℝ) (C.litCount : ℝ) hc hlam hnpos hbig
    (Nat.cast_nonneg _) (h n hn0 C t o φ ht hφ hval) hL

end GenusReadBounds

#print axioms GenusReadBounds.linear_reads_force_polynomial_genus
#print axioms GenusReadBounds.stretch_bound
#print axioms GenusReadBounds.compile
#print axioms GenusReadBounds.genus_read_lower_bound
