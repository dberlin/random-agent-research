module

public import FilteredWords.Counter
public import FilteredWords.Wedge

@[expose] public section

/-! # Representative counters on linear matroids (note §6, entry `linear-extension-counter`)

Records are weighted independent `p`-sets of the columns of a matrix over a field `F`; queries are
label sets `Y` with `|Y| ≤ q`, `p + q = k`. The quantity of a query is the weight of the records
disjoint from `Y` with `P ∪ Y` independent. We compress the columns to `k` rows over `F(z)`
(`compressCol`), represent each record by its `p`-wedge in `⋀^p F(z)^k` (dimension `binom(k,p)`), and
each query by the linear test "wedge with `Y`" (`wedgeTest`); then we run the layered counter of
`Counter.lean`. The number of queries is at most `(n+1)^q`. -/

namespace FilteredWords

open Finset

theorem card_small_subsets_le (n q : ℕ) :
    ((univ : Finset (Finset (Fin n))).filter (fun Y => Y.card ≤ q)).card ≤ (n + 1) ^ q := by
  classical
  have h1 : (univ : Finset (Finset (Fin n))).filter (fun Y => Y.card ≤ q) =
      (range (q + 1)).biUnion (fun j => powersetCard j (univ : Finset (Fin n))) := by
    ext Y; simp [mem_powersetCard]
  rw [h1]
  refine (card_biUnion_le).trans ?_
  simp only [card_powersetCard, card_univ, Fintype.card_fin]
  rw [add_pow]
  refine sum_le_sum (fun j hj => ?_)
  have hjq : j ≤ q := Nat.lt_succ_iff.mp (mem_range.mp hj)
  calc n.choose j ≤ n ^ j := Nat.choose_le_pow _ _
    _ ≤ n ^ j * 1 ^ (q - j) * q.choose j := by
        simp only [one_pow, mul_one]
        exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hjq)

variable {F : Type*} [Field F] {n r k p q : ℕ}

/-- The extension mass of query `Y` for record weights `w`. -/
noncomputable def extWeight {ρ : Type*} [Fintype ρ] (c : Fin n → Fin r → F)
    (Pset : ρ → Finset (Fin n)) (w : ρ → ℕ) (Y : Finset (Fin n)) : ℕ := by
  classical exact ∑ i ∈ univ.filter (fun i =>
    Disjoint (Pset i) Y ∧ LinearIndependent F (fun s : (Pset i ∪ Y : Finset (Fin n)) => c s)), w i

/-- **Representative counters on linear matroids** (note §6). For a linear matroid given by `n`
columns `c` over a field `F`, `p + q = k`, records `ρ` that are independent `p`-sets with positive
integer weights `m`, and every integer `K ≥ 1`: there is a random thinning (output integer weights
`est ω`) such that on every tape at most `(2K+2) binom(k,p)` records are kept, every record keeps its
expected weight, for every query `Y` with `|Y| ≤ q` the thinned extension weight is positive iff the
true one is (on every tape), and if `K ≥ 3 ε⁻² ln (2 (n+1)^q / δ)` then all queries with `|Y| ≤ q` are
within relative error `ε` simultaneously with probability at least `1 - δ`. -/
theorem linear_extension_counter {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (c : Fin n → Fin r → F) (hk : p + q = k)
    (Pset : ρ → Finset (Fin n)) (hcard : ∀ i, (Pset i).card = p)
    (hind : ∀ i, LinearIndependent F (fun s : (Pset i : Finset (Fin n)) => c s))
    (m : ρ → ℕ) (hm : ∀ i, 0 < m i) (K : ℕ) (hK : 1 ≤ K) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (est : Ω → ρ → ℕ),
      (∀ ω, (univ.filter fun i => est ω i ≠ 0).card ≤ (2 * K + 2) * k.choose p) ∧
      (∀ i, Ex (fun ω => (est ω i : ℝ)) = m i) ∧
      (∀ Y : Finset (Fin n), Y.card ≤ q → ∀ ω,
        0 < extWeight c Pset (est ω) Y ↔ 0 < extWeight c Pset m Y) ∧
      (∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ →
        3 / ε ^ 2 * Real.log (2 * ((n + 1) ^ q : ℕ) / δ) ≤ K →
        1 - δ ≤ Pr (fun ω => ∀ Y : Finset (Fin n), Y.card ≤ q →
          |(extWeight c Pset (est ω) Y : ℝ) - extWeight c Pset m Y| ≤
            ε * extWeight c Pset m Y)) := by
  classical
  set L := RatFunc F
  set v : ρ → ⋀[L]^p (Fin k → L) := fun i => wedgeRec (compressCol k c) p (Pset i) (hcard i)
  set T : Finset (Fin n) → (⋀[L]^p (Fin k → L)) →ₗ[L] ExteriorAlgebra L (Fin k → L) :=
    fun Y => wedgeTest (K := L) (compressCol k c) p Y
  have htest : ∀ Y : Finset (Fin n), Y.card ≤ q → ∀ i,
      (T Y (v i) ≠ 0 ↔ Disjoint (Pset i) Y ∧
        LinearIndependent F (fun s : (Pset i ∪ Y : Finset (Fin n)) => c s)) := by
    intro Y hY i
    exact compress_wedgeTest_ne_zero_iff c (Pset i) Y (hcard i) (by omega)
  have hv : ∀ i, v i ≠ 0 := by
    intro i h
    have h0 := (htest ∅ (Nat.zero_le _) i).mpr ⟨disjoint_empty_right _, by
      rw [Finset.union_empty]; exact hind i⟩
    exact h0 (by rw [h, map_zero])
  have hlive : ∀ Y : Finset (Fin n), Y.card ≤ q → ∀ w : ρ → ℕ,
      Counter.liveMass L v (T Y) w = extWeight c Pset w Y := by
    intro Y hY w
    unfold Counter.liveMass extWeight
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i; simp only [mem_filter, mem_univ, true_and]
    exact htest Y hY i
  have hrank : Counter.totalRank L v ≤ k.choose p := by
    unfold Counter.totalRank
    exact (Submodule.finrank_le _).trans (finrank_wedgeSpace (K := L) k p).le
  obtain ⟨Ω, i1, i2, est, h1, h2, h3, h4⟩ := Counter.layered_counter L K hv hm hK
  refine ⟨Ω, i1, i2, est, fun ω => (h1 ω).trans (Nat.mul_le_mul_left _ hrank), h2, ?_, ?_⟩
  · intro Y hY ω
    have := h3 _ (T Y) ω
    rwa [hlive Y hY, hlive Y hY] at this
  · intro ε δ hε0 hε1 hδ hKb
    set Q := ((univ : Finset (Finset (Fin n))).filter (fun Y => Y.card ≤ q)).image T
    have hQ : Q.card ≤ (n + 1) ^ q := card_image_le.trans (card_small_subsets_le n q)
    have hQpos : 0 < Q.card := card_pos.mpr ⟨T ∅, mem_image.mpr ⟨∅, by simp, rfl⟩⟩
    have hlog : Real.log (2 * Q.card / δ) ≤ Real.log (2 * ((n + 1) ^ q : ℕ) / δ) := by
      apply Real.log_le_log (by positivity)
      gcongr
    have hKQ : 3 / ε ^ 2 * Real.log (2 * Q.card / δ) ≤ K :=
      le_trans (mul_le_mul_of_nonneg_left hlog (by positivity)) hKb
    refine (h4 _ Q ε δ hε0 hε1 hδ hKQ).trans (Counter.Pr_mono (fun ω h Y hY => ?_))
    have hmem : T Y ∈ Q := mem_image.mpr ⟨Y, by simp [hY], rfl⟩
    have := h (T Y) hmem
    rw [hlive Y hY, hlive Y hY] at this
    exact this

/-- The accuracy parameter of `linear_extension_counter` can be taken as
`K = max 1 ⌈3 ε⁻² ln (2 (n+1)^q / δ)⌉`, which is at most `max 0 (3 ε⁻² (ln 2 + q ln (n+1) + ln (1/δ))) + 2`;
so the support bound `(2K+2) binom(k,p)` is `O(binom(k,p) ε⁻² (1 + q log(n+1) + log(1/δ)))`. -/
theorem counter_K_choice (n q : ℕ) {ε δ : ℝ} (hδ : 0 < δ) :
    let K := max 1 ⌈3 / ε ^ 2 * Real.log (2 * ((n + 1) ^ q : ℕ) / δ)⌉₊
    1 ≤ K ∧ 3 / ε ^ 2 * Real.log (2 * ((n + 1) ^ q : ℕ) / δ) ≤ K ∧
      (K : ℝ) ≤ max 0 (3 / ε ^ 2 * (Real.log 2 + q * Real.log (n + 1) + Real.log (1 / δ))) + 2 := by
  intro K
  have hlog : Real.log (2 * ((n + 1) ^ q : ℕ) / δ) =
      Real.log 2 + q * Real.log (n + 1) + Real.log (1 / δ) := by
    push_cast
    rw [div_eq_mul_one_div, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) (by positivity), Real.log_pow]
  set c := 3 / ε ^ 2 * Real.log (2 * ((n + 1) ^ q : ℕ) / δ) with hc
  have hc' : 3 / ε ^ 2 * (Real.log 2 + q * Real.log (n + 1) + Real.log (1 / δ)) = c := by
    rw [hc, hlog]
  rw [hc']
  have hKle : K ≤ 1 + ⌈c⌉₊ := by show max 1 ⌈c⌉₊ ≤ _; omega
  refine ⟨le_max_left _ _, (Nat.le_ceil c).trans (by exact_mod_cast le_max_right _ _), ?_⟩
  have h1 : (K : ℝ) ≤ 1 + (⌈c⌉₊ : ℝ) := by exact_mod_cast hKle
  have h2 : (⌈c⌉₊ : ℝ) ≤ max 0 c + 1 := by
    have := Nat.ceil_lt_add_one (le_max_left 0 c)
    have h3 : ⌈c⌉₊ ≤ ⌈max 0 c⌉₊ := Nat.ceil_mono (le_max_right 0 c)
    have : (⌈c⌉₊ : ℝ) ≤ ⌈max 0 c⌉₊ := by exact_mod_cast h3
    linarith
  linarith

end FilteredWords
