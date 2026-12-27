module

public import AffineMem.Theorem1
public import AffineMem.Theorem2
public import AffineMem.Theorem3
public import AffineMem.Theorem4
public import AffineMem.Attain

/-! # The numbered theorems of the paper

One statement per numbered theorem, with the attainment claims of Section 1, followed by the axioms used.
The definitions are in `AffineMem.Defs` (sources, chains, divergences, costs, ranks, `Φ`, `L`) and
`AffineMem.TwoBit` (the two-bit source).  No published result is assumed as a hypothesis. -/

@[expose] public section

namespace AffineMemory

open Finset Module

section General

variable {s : ℕ} {κ : Fin s → Type} [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]
  (C : Submodule (ZMod 2) (Blocks κ)) (w : ℕ → ℕ)

/-- Section 1: for every order `α > 0`, including `1` and `∞`, the minima `A_N` and `A_N^aff` are attained
and finite. -/
theorem headline_minima {α : ENNReal} (h0 : 0 < α) {N : ℕ} (hN : 1 ≤ N) :
    (∃ Q ∈ chainLaws (Blk (κN N κ)) (wN N w),
      renyiDiv α (srcLaw (powN N C)) Q = costA α C w N) ∧
    (∃ Q ∈ chainLaws (Blk (κN N κ)) (wN N w), IsUniformAffine Q ∧
      renyiDiv α (srcLaw (powN N C)) Q = costAaff α C w N) ∧
    costA α C w N ≠ ⊤ ∧ costAaff α C w N ≠ ⊤ :=
  minima_attained C w h0 hN

/-- **Theorem 1 (cut price).**  If the cut set `J` attains `D` and its partition has `p` parts, then
`A_N = A_N^aff = N D` for every order `α > 0` with `α ≥ 1 - 1/p`, including `∞`.  One uniform affine
enlargement of the source is a chain law realizing all orders and the least pointwise price.  Its
projection to the first `s'` blocks is the enlargement of the projected source.  For each `p ≥ 2` the
threshold is sharp. -/
theorem headline_theorem1 (N : ℕ) :
    (∀ J ∈ cutSets s, gapJ J C - (wsum w J : ℤ) = priceD C w → ∀ α : ENNReal, 0 < α →
      (α = ⊤ ∨ (1 : ℝ) - 1 / ((parts s J).card : ℝ) ≤ α.toReal) →
        costA α C w N = (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal) ∧
        costAaff α C w N = (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal)) ∧
    (∃ Q ∈ chainLaws (Blk (κN N κ)) (wN N w), IsUniformAffine Q ∧
      (∀ α : ENNReal, 0 < α →
        renyiDiv α (srcLaw (powN N C)) Q = (((N : ℝ) * (priceD C w : ℝ) : ℝ) : EReal)) ∧
      (∀ y, srcLaw (powN N C) y ≤ (2 : ℝ) ^ ((N : ℝ) * (priceD C w : ℝ)) * Q y) ∧
      (∀ Q' ∈ chainLaws (Blk (κN N κ)) (wN N w), ∀ d : ℝ,
        (∀ y, srcLaw (powN N C) y ≤ (2 : ℝ) ^ d * Q' y) → (N : ℝ) * (priceD C w : ℝ) ≤ d) ∧
      Q = unifOn (enlargement (powN N C) (wN N w) : Set (Blocks (κN N κ))) ∧
      ∀ (s' : ℕ) (h : s' ≤ s), pushLaw (prefixProj (κN N κ) h) Q =
        unifOn (enlargement ((powN N C).map (prefixProj (κN N κ) h)) (wN N w) : Set _)) ∧
    (∀ p : ℕ, 2 ≤ p → ∀ a : ℝ, 0 < a → a < 1 - 1 / (p : ℝ) → 1 ≤ N →
      (∃ J ∈ cutSets p, gapJ J (repC p) - (wsum (fun _ => 0) J : ℤ) =
        priceD (repC p) (fun _ => 0) ∧ (parts p J).card = p) ∧
      costA (ENNReal.ofReal a) (repC p) (fun _ => 0) N <
        (((N : ℝ) * (priceD (repC p) (fun _ => 0) : ℝ) : ℝ) : EReal)) := by
  obtain ⟨h1, h2, -, h4, h5, h6⟩ := theorem1_enlargement_explicit C w N
  exact ⟨fun J hJ hm α h0 hα => theorem1_cut_price C w N hJ hm h0 hα,
    ⟨_, h1, h2, h5, h4, h6, rfl, fun s' h => theorem1_prefix (powN N C) (wN N w) h⟩,
    fun p hp a h0 ha hN => theorem1_sharp hp h0 ha N hN⟩

/-- **Theorem 2 (finite flags).**  With `t = a/(1-a)`: formula (3) for every `N ≥ 1`; nested optimizers of
at most `k+1` spaces for both minima; and an `m₀` all of whose multiples attain the limit at every order
below one simultaneously. -/
theorem headline_theorem2 (hs : 0 < s) :
    (∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 1 ≤ N →
      (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N ∧
      costA (ENNReal.ofReal a) C w N ≤ costAaff (ENNReal.ofReal a) C w N ∧
      costAaff (ENNReal.ofReal a) C w N =
        (((N : ℝ) * limitLN N (a / (1 - a)) C w : ℝ) : EReal) ∧
      limitLN N (a / (1 - a)) C w ≤ limitL (a / (1 - a)) C w +
        (1 + a / (1 - a)) * max ((s : ℝ) - 1 - a / (1 - a)) 0 / s *
          ((finrank (ZMod 2) C : ℝ) / N)) ∧
    (∀ t : ℝ, ∀ N : ℕ, 1 ≤ N →
      (∃ μ, IsLawOn C μ ∧ Phi t C w μ = limitL t C w ∧ IsNested μ ∧
        (univ.filter fun V => μ V ≠ 0).card ≤ finrank (ZMod 2) C + 1) ∧
      (∃ μ, IsLawOnN N C μ ∧ Phi t C w μ = limitLN N t C w ∧ IsNested μ ∧
        (univ.filter fun V => μ V ≠ 0).card ≤ finrank (ZMod 2) C + 1)) ∧
    (∃ m0 : ℕ, 0 < m0 ∧ ∀ a : ℝ, 0 < a → a < 1 → ∀ N : ℕ, 1 ≤ N → m0 ∣ N →
      costA (ENNReal.ofReal a) C w N = (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ∧
      costAaff (ENNReal.ofReal a) C w N = (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal)) :=
  ⟨fun _ h0 h1 _ hN => theorem2_formula C w h0 h1 hs hN, fun t _ hN => theorem2_flags C w t hN,
    theorem2_period C w⟩

end General

/-- **Theorem 3 (two-bit source).**  See `theorem3_two_bit`. -/
theorem headline_theorem3 :
    limitL ((2 / 3) / (1 - 2 / 3)) tbC tbW = 7 / 2 ∧
    costA (ENNReal.ofReal (2 / 3)) tbC tbW 1 =
      ((4 - Real.logb 2 (2 * (3 + √3) / 9) : ℝ) : EReal) ∧
    costAaff (ENNReal.ofReal (2 / 3)) tbC tbW 1 = ((4 : ℝ) : EReal) ∧
    (7 / 2 : ℝ) < 4 - Real.logb 2 (2 * (3 + √3) / 9) ∧
    4 - Real.logb 2 (2 * (3 + √3) / 9) < (4 : ℝ) ∧
    (∀ N : ℕ, 1 ≤ N → Even N →
      costA (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 : ℝ) : EReal) ∧
      costAaff (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 : ℝ) : EReal)) ∧
    (∀ N : ℕ, Odd N →
      ((7 * N / 2 + 1 / 10 ^ 14 : ℝ) : EReal) ≤ costA (ENNReal.ofReal (2 / 3)) tbC tbW N ∧
      costA (ENNReal.ofReal (2 / 3)) tbC tbW N ≤
        ((7 * N / 2 + ((4 - Real.logb 2 (2 * (3 + √3) / 9)) - 7 / 2) : ℝ) : EReal) ∧
      costAaff (ENNReal.ofReal (2 / 3)) tbC tbW N = ((7 * N / 2 + 1 / 2 : ℝ) : EReal)) :=
  theorem3_two_bit

/-- **Theorem 4 (prescribed divisibility).**  For each order `0 < a < 1` and `r ≥ 2` there is a binary
linear source with exactly one positive budget such that `A_N = N L ↔ r ∣ N` and
`A_N^aff = N L ↔ r ∣ N`, while on nonmultiples `c ≤ A_N - N L ≤ c'` with `c > 0`. -/
theorem headline_theorem4 {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) {r : ℕ} (hr : 2 ≤ r) :
    ∃ (s : ℕ) (n : Fin s → ℕ) (C : Submodule (ZMod 2) (Blocks fun i => Fin (n i))) (w : ℕ → ℕ)
      (j₀ : ℕ), 1 ≤ j₀ ∧ j₀ ≤ s - 1 ∧ 0 < w j₀ ∧ (∀ j, j ≠ j₀ → w j = 0) ∧
      (∀ N : ℕ, 1 ≤ N → (costA (ENNReal.ofReal a) C w N =
        (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ↔ r ∣ N)) ∧
      (∀ N : ℕ, 1 ≤ N → (costAaff (ENNReal.ofReal a) C w N =
        (((N : ℝ) * limitL (a / (1 - a)) C w : ℝ) : EReal) ↔ r ∣ N)) ∧
      ∃ c c' : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N → ¬ r ∣ N →
        (((N : ℝ) * limitL (a / (1 - a)) C w + c : ℝ) : EReal) ≤ costA (ENNReal.ofReal a) C w N ∧
        costA (ENNReal.ofReal a) C w N ≤
          (((N : ℝ) * limitL (a / (1 - a)) C w + c' : ℝ) : EReal) :=
  theorem4_period ha0 ha1 hr

end AffineMemory

end

#print axioms AffineMemory.headline_minima
#print axioms AffineMemory.headline_theorem1
#print axioms AffineMemory.headline_theorem2
#print axioms AffineMemory.headline_theorem3
#print axioms AffineMemory.headline_theorem4
