module

public import FitAssignment
public import RecoverNormalize
public import RecoverGraph
public import Mathlib.NumberTheory.Bertrand

@[expose] public section

/-!
# The complete fitting search of Theorem 8

`fitSearch A f u` looks for `x` with `A x = f` up to at most `u` disagreements. It
tests the empty vector in dimension zero, compresses the observations to the retained
pool, tries the constant tuples of a pool of size at most one, and otherwise enumerates
all starts and words of the walk graph on `𝔽_p^ℓ`, where `p` is the first prime found by
trial division at or above `P = 16 t² ⌈log₂(M+1)⌉`, `ℓ = ⌈log_p M⌉`, and the pool is
assigned cyclically to the `p^ℓ` vertices. Every returned vector passes the full check.

The guarantee `fitSearch_complete` has no analytic hypotheses left: normalization is
`walkNormalization` and contraction is `curve_contraction`.

For the prime we use Bertrand's postulate from Mathlib (`Nat.exists_prime_lt_and_le_two_mul`),
which gives a prime in `(P, 2P] ⊆ [P, 16P]`, instead of the paper's Chebyshev-type count.
-/


namespace ThresholdCounting.Recover
open Finset Matrix ThresholdCounting.ImplicitRecovery

/-! ## Prime search by trial division -/

/-- Trial division: `n ≥ 2` and no `d` with `2 ≤ d < n` divides `n`. -/
def isPrimeTD (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range n).all fun d => decide (d < 2) || decide (n % d ≠ 0)

theorem isPrimeTD_iff (n : ℕ) : isPrimeTD n = true ↔ n.Prime := by
  rw [Nat.prime_def_lt']
  simp only [isPrimeTD, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, ne_eq, Nat.dvd_iff_mod_eq_zero]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm hmn => ?_⟩
    rcases h m hmn with h' | h'
    · exact absurd h' (by omega)
    · exact h'
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hmn => ?_⟩
    by_cases hm : m < 2
    · exact Or.inl hm
    · exact Or.inr (h m (by omega) hmn)

/-- The first prime among `P, P+1, …, 2P`, found by trial division. -/
def primeSearch (P : ℕ) : ℕ :=
  (((List.range (P + 1)).map (P + ·)).find? isPrimeTD).getD 2

theorem primeSearch_spec {P : ℕ} (hP : 0 < P) :
    (primeSearch P).Prime ∧ P ≤ primeSearch P ∧ primeSearch P ≤ 2 * P := by
  obtain ⟨q, hq, hPq, hq2⟩ := Nat.exists_prime_lt_and_le_two_mul P hP.ne'
  have hsome : (((List.range (P + 1)).map (P + ·)).find? isPrimeTD).isSome := by
    rw [List.find?_isSome]
    exact ⟨q, List.mem_map.mpr ⟨q - P, List.mem_range.mpr (by omega), by omega⟩,
      (isPrimeTD_iff q).mpr hq⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hsome
  have hmem := List.mem_of_find?_eq_some ha
  have hpr := List.find?_some ha
  obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hmem
  rw [List.mem_range] at hk
  simp only [primeSearch, ha, Option.getD_some]
  exact ⟨(isPrimeTD_iff _).mp hpr, by omega, by omega⟩

/-! ## Numbering vertices and words -/

section Coding
variable (p : ℕ)

/-- The base-`p` number of a vertex. -/
def encodeV {ℓ : ℕ} (v : Fin ℓ → ZMod p) : ℕ := ∑ j, (v j).val * p ^ (j : ℕ)

/-- The vertex with the base-`p` digits of `n`. -/
def decodeV (ℓ n : ℕ) : Fin ℓ → ZMod p := fun j => ((n / p ^ (j : ℕ) % p : ℕ) : ZMod p)

/-- The word whose base-`p²` digits are the letters of `r`, letter `c ↦ (c mod p, c div p)`. -/
def decodeW (k r : ℕ) : Fin k → ZMod p × ZMod p := fun j =>
  (((r / (p * p) ^ (j : ℕ) % (p * p) % p : ℕ) : ZMod p),
    ((r / (p * p) ^ (j : ℕ) % (p * p) / p : ℕ) : ZMod p))

variable [NeZero p]

def digitsV {ℓ : ℕ} (v : Fin ℓ → ZMod p) : Fin ℓ → Fin p := fun j => ⟨(v j).val, ZMod.val_lt _⟩

theorem encodeV_eq {ℓ : ℕ} (v : Fin ℓ → ZMod p) :
    encodeV p v = (finFunctionFinEquiv (digitsV p v) : ℕ) := by
  rw [finFunctionFinEquiv_apply]; rfl

theorem encodeV_lt {ℓ : ℕ} (v : Fin ℓ → ZMod p) : encodeV p v < p ^ ℓ := by
  rw [encodeV_eq]; exact (finFunctionFinEquiv (digitsV p v)).isLt

theorem decodeV_encodeV {ℓ : ℕ} (v : Fin ℓ → ZMod p) : decodeV p ℓ (encodeV p v) = v := by
  funext j
  have h := congrArg (fun g => (g j : ℕ)) (finFunctionFinEquiv.symm_apply_apply (digitsV p v))
  simp only [finFunctionFinEquiv_symm_apply_val] at h
  simp only [decodeV, ← encodeV_eq] at h ⊢
  rw [h]
  exact ZMod.natCast_zmod_val (v j)

theorem decodeW_surj {k : ℕ} (w : Fin k → ZMod p × ZMod p) :
    ∃ r < (p * p) ^ k, decodeW p k r = w := by
  have hpp : NeZero (p * p) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne p)⟩
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  let c : Fin k → Fin (p * p) := fun j => ⟨(w j).1.val + p * (w j).2.val, by
    have h1 := ZMod.val_lt (w j).1
    have h2 := ZMod.val_lt (w j).2
    nlinarith⟩
  refine ⟨finFunctionFinEquiv c, (finFunctionFinEquiv c).isLt, ?_⟩
  funext j
  have h := congrArg (fun g => (g j : ℕ)) (finFunctionFinEquiv.symm_apply_apply c)
  simp only [finFunctionFinEquiv_symm_apply_val] at h
  simp only [decodeW, h, c]
  have h1 := ZMod.val_lt (w j).1
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.add_mul_div_left _ _ hp,
    Nat.div_eq_of_lt h1, zero_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

/-- The vertex numbering used by the cyclic assignment. -/
noncomputable def vertexNumber (ℓ : ℕ) :
    (Fin ℓ → ZMod p) ≃ Fin (Fintype.card (Fin ℓ → ZMod p)) :=
  Equiv.ofBijective (fun v => ⟨encodeV p v, by simpa [ZMod.card] using encodeV_lt p v⟩) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun v w h => ?_, by simp⟩
    have := congrArg (decodeV p ℓ) (congrArg Fin.val h)
    simpa only [decodeV_encodeV] using this)

theorem vertexNumber_val {ℓ : ℕ} (v : Fin ℓ → ZMod p) : (vertexNumber p ℓ v : ℕ) = encodeV p v :=
  rfl

end Coding

/-! ## The pool as an ordered list -/

section Pool
variable {m t : ℕ}

/-- The retained pool, listed in increasing index order. -/
def poolList (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) : List (Fin m) :=
  (List.finRange m).filter fun i => decide (i ∈ retainedPool A u (List.finRange m))

theorem mem_poolList {A : Matrix (Fin m) (Fin t) ℚ} {u : ℕ} {i : Fin m} :
    i ∈ poolList A u ↔ i ∈ retainedPool A u (List.finRange m) := by
  simp [poolList]

theorem poolList_nodup (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) : (poolList A u).Nodup :=
  (List.nodup_finRange m).filter _

theorem poolList_length (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) :
    (poolList A u).length = (retainedPool A u (List.finRange m)).card := by
  rw [← List.toFinset_card_of_nodup (poolList_nodup A u)]
  congr 1
  ext i
  simp [mem_poolList]

/-- The order of the pool given by the list. -/
def poolOrder (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ) :
    ↥(retainedPool A u (List.finRange m)) ≃ Fin (retainedPool A u (List.finRange m)).card :=
  ((Equiv.subtypeEquivRight fun _ => mem_poolList).symm.trans
    (List.Nodup.getEquiv _ (poolList_nodup A u)).symm).trans (finCongr (poolList_length A u))

theorem poolOrder_symm_val (A : Matrix (Fin m) (Fin t) ℚ) (u : ℕ)
    (k : Fin (retainedPool A u (List.finRange m)).card) :
    ((poolOrder A u).symm k).val = (poolList A u).get ⟨k, by rw [poolList_length]; exact k.isLt⟩ := by
  simp [poolOrder]

end Pool

/-! ## The search -/

section Search
variable {m t : ℕ}

/-- The walk phase on a pool of size `M = pl.length ≥ 1`. -/
def walkPhase (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) (pl : List (Fin m))
    (hpl : 0 < pl.length) : Option (Fin t → ℚ) :=
  let M := pl.length
  let p := primeSearch (16 * t ^ 2 * Nat.clog 2 (M + 1))
  let ℓ := Nat.clog p M
  let idx : (Fin ℓ → ZMod p) → Fin m := fun v => pl.get ⟨encodeV p v % M, Nat.mod_lt _ hpl⟩
  (List.range (p ^ ℓ)).findSome? fun n =>
    (List.range ((p * p) ^ Fintype.card (Fin t))).findSome? fun r =>
      walkCandidate A f u (idx ∘ destinations (curveStep p ℓ) _ (decodeV p ℓ n) (decodeW p _ r))

/-- **The fitting search** used twice in the recovery. -/
def fitSearch (A : Matrix (Fin m) (Fin t) ℚ) (f : Fin m → ℚ) (u : ℕ) : Option (Fin t → ℚ) :=
  if t = 0 then (if hammingNorm (A *ᵥ 0 - f) ≤ u then some 0 else none) else
    if h : 2 ≤ (poolList A u).length then walkPhase A f u (poolList A u) (by omega)
    else (poolList A u).findSome? fun i => walkCandidate A f u (fun _ => i)

variable {A : Matrix (Fin m) (Fin t) ℚ} {f : Fin m → ℚ} {u : ℕ} {x y : Fin t → ℚ}

theorem walkPhase_pass {pl : List (Fin m)} {hpl : 0 < pl.length}
    (h : walkPhase A f u pl hpl = some y) : Pass A f u y := by
  obtain ⟨n, -, hn⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hn
  exact walkCandidate_pass hr

/-- Every returned vector passes the check on all observations. -/
theorem fitSearch_pass (h : fitSearch A f u = some y) : Pass A f u y := by
  unfold fitSearch at h
  split at h
  · split at h
    · next hpass => cases h; exact hpass
    · cases h
  · split at h
    · exact walkPhase_pass h
    · obtain ⟨i, -, hi⟩ := List.exists_of_findSome?_eq_some h
      exact walkCandidate_pass hi

/-- The good-predictor condition makes the passing fit unique. -/
theorem pass_unique (hg : GoodOutside A f u x) (hy : Pass A f u y) :
    y = x := by
  classical
  by_contra hne
  let z : Fin t → ℝ := fun k => ((y k - x k : ℚ) : ℝ)
  have hz : z ≠ 0 := by
    intro h0
    apply hne
    funext k
    have := congrFun h0 k
    simp only [z, Pi.zero_apply, Rat.cast_eq_zero, sub_eq_zero] at this
    exact this
  have hlarge := hg z hz
  have hsub : (univ.filter fun i => (A *ᵥ x) i = f i ∧ (∑ k, (A i k : ℝ) * z k) ≠ 0) ⊆
      univ.filter fun i => (A *ᵥ y - f) i ≠ 0 := by
    intro i hi
    obtain ⟨-, hxi, hzi⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨mem_univ _, fun h0 => hzi ?_⟩
    have hyi : (A *ᵥ y) i = f i := sub_eq_zero.mp h0
    have : (A *ᵥ (y - x)) i = 0 := by rw [mulVec_sub, Pi.sub_apply, hyi, hxi, sub_self]
    have hcast := congrArg (fun q : ℚ => (q : ℝ)) this
    simpa [z, mulVec, dotProduct] using hcast
  exact absurd (hlarge.trans_le (card_le_card hsub)) (not_lt.mpr hy)

theorem ne_zero_of_two_le {M : ℕ} (h : 2 ≤ M) : 0 < M := by omega

/-- **Completeness of the fitting search.** If `x` passes and every linear hyperplane
misses more than `u` agreeing predictors, the search returns exactly `x`. -/
theorem fitSearch_complete (hp : Pass A f u x) (hg : GoodOutside A f u x) :
    fitSearch A f u = some x := by
  classical
  -- it suffices to return something
  suffices hs : (fitSearch A f u).isSome by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
    rw [hy, pass_unique hg (fitSearch_pass hy)]
  unfold fitSearch
  by_cases ht : t = 0
  · subst ht
    have hx : x = 0 := Subsingleton.elim _ _
    subst hx
    simp only [ite_true]
    rw [ite_eq_left (show hammingNorm (A *ᵥ 0 - f) ≤ u from hp)]
    rfl
  rw [ite_eq_right ht]
  have : Nonempty (Fin t) := ⟨⟨0, Nat.pos_of_ne_zero ht⟩⟩
  have hcard : Fintype.card (Fin t) = t := Fintype.card_fin t
  set P := retainedPool A u (List.finRange m) with hP
  have hlen := poolList_length A u
  by_cases h2 : 2 ≤ (poolList A u).length
  · rw [dite_eq_left h2]
    set M := (poolList A u).length with hM
    set P0 := 16 * t ^ 2 * Nat.clog 2 (M + 1) with hP0
    have hlog : 1 ≤ Nat.clog 2 (M + 1) := Nat.clog_pos (by norm_num) (by omega)
    have hP0pos : 0 < P0 := by positivity
    obtain ⟨hprime, hPp, -⟩ := primeSearch_spec hP0pos
    set p := primeSearch P0 with hp_def
    have : Fact p.Prime := ⟨hprime⟩
    have hp1 : 1 < p := hprime.one_lt
    set ℓ := Nat.clog p M with hℓ
    -- parameters
    have hhM : M ≤ p ^ ℓ := Nat.le_pow_clog hp1 M
    have hℓ1 : ℓ - 1 ≤ Nat.clog 2 (M + 1) := by
      have h1 : p ^ (ℓ - 1) < M := by
        have := Nat.pow_pred_clog_lt_self p (show 1 < M by omega)
        simpa [Nat.pred_eq_sub_one] using this
      have h2 : 2 ^ (ℓ - 1) ≤ p ^ (ℓ - 1) := Nat.pow_le_pow_left hp1 _
      have h3 : M + 1 ≤ 2 ^ Nat.clog 2 (M + 1) := Nat.le_pow_clog (by norm_num) _
      by_contra hc
      push Not at hc
      have : 2 ^ Nat.clog 2 (M + 1) ≤ 2 ^ (ℓ - 1) := Nat.pow_le_pow_right (by norm_num) hc.le
      omega
    have hcontr : 16 * (Fintype.card (Fin t)) ^ 2 * (ℓ - 1) ≤ p := by
      rw [hcard]
      calc 16 * t ^ 2 * (ℓ - 1) ≤ 16 * t ^ 2 * Nat.clog 2 (M + 1) := Nat.mul_le_mul_left _ hℓ1
        _ = P0 := rfl
        _ ≤ p := hPp
    have hc := curve_contraction (p := p) (ℓ := ℓ) (Fintype.card (Fin t)) hcontr
    have hG : Fintype.card (ZMod p × ZMod p) = p ^ 2 := by simp [Fintype.card_prod, ZMod.card, sq]
    have hh : P.card ≤ Fintype.card (Fin ℓ → ZMod p) := by
      simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rw [← hlen]; exact hhM
    obtain ⟨hmem, -, -⟩ := retained_walk_search hp hg (List.finRange m) (List.mem_finRange)
      (vertexNumber p ℓ) (poolOrder A u) hh hc hG (walkNormalization _)
    obtain ⟨⟨v, w⟩, -, hvw⟩ := mem_biUnion.mp hmem
    have hcand := Option.mem_toFinset.mp hvw
    -- the assignment of the existing development is the one used by the search
    have hidx : (Subtype.val ∘ cyclicAssignment (vertexNumber p ℓ) (poolOrder A u)
        (retainedPool_pos hp hg (List.finRange m) (List.mem_finRange))) =
        fun v => (poolList A u).get ⟨encodeV p v % M, Nat.mod_lt _ (by omega)⟩ := by
      funext v
      simp only [Function.comp_apply, cyclicAssignment, poolOrder_symm_val, vertexNumber_val]
      congr 2
      rw [hlen]
    rw [hidx] at hcand
    obtain ⟨r, hr, hrw⟩ := decodeW_surj p w
    unfold walkPhase
    simp only
    rw [List.findSome?_isSome_iff]
    refine ⟨encodeV p v, List.mem_range.mpr (encodeV_lt p v), ?_⟩
    rw [List.findSome?_isSome_iff]
    refine ⟨r, List.mem_range.mpr hr, ?_⟩
    rw [decodeV_encodeV, hrw]
    exact Option.isSome_iff_exists.mpr ⟨x, hcand⟩
  · rw [dite_eq_right h2]
    have hsmall := (small_pool_search hp hg (List.finRange m) List.mem_finRange
      (Or.inr (by rw [← hlen]; omega))).1
    unfold smallPoolSearch at hsmall
    rw [ite_eq_right (by rw [hcard]; exact ht)] at hsmall
    obtain ⟨i, hi, hix⟩ := mem_biUnion.mp hsmall
    rw [List.findSome?_isSome_iff]
    exact ⟨i, mem_poolList.mpr hi, Option.isSome_iff_exists.mpr ⟨x, Option.mem_toFinset.mp hix⟩⟩

end Search

end ThresholdCounting.Recover
