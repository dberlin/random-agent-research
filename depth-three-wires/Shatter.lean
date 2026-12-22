import Mathlib
import Rectangle
import Numeric

/-!
# Shattered sets of cells, and tails of binomial sums

Lemma 19 of the paper: a family `Λ` of vectors in `{0,1}^K` shatters at least `|Λ|` subsets of
`[K]` (Pajor's form of the Sauer–Shelah lemma, `Finset.card_le_card_shatterer` in Mathlib), so a
family with more than `#{S : |S| ≤ s}` members shatters a set of `s + 1` coordinates.  Then the
elementary tail bound `x ^ K · #{S : |S| ≤ a} ≤ x ^ a (x + 1) ^ K`, which replaces the entropy
estimate of the paper, and the numerical inequality used for `K = 128 P` cells.
-/

namespace DepthThree

open Finset

/-- `Λ` shatters `S`: every pattern on `S` is the restriction of a member of `Λ`. -/
def ShattersB {K : ℕ} (Λ : Finset (Fin K → Bool)) (S : Finset (Fin K)) : Prop :=
  ∀ pat : Fin K → Bool, ∃ v ∈ Λ, ∀ i ∈ S, v i = pat i

/-- The support of a Boolean vector. -/
def supp {K : ℕ} (v : Fin K → Bool) : Finset (Fin K) := univ.filter (fun i => v i = true)

theorem supp_injective {K : ℕ} : Function.Injective (supp (K := K)) := by
  intro v v' h
  funext i
  have := congrArg (fun S => i ∈ S) h
  simp only [supp, mem_filter, mem_univ, true_and, eq_iff_iff] at this
  cases hv : v i <;> cases hv' : v' i <;> simp_all

theorem shattersB_iff {K : ℕ} (Λ : Finset (Fin K → Bool)) (S : Finset (Fin K)) :
    ShattersB Λ S ↔ (Λ.image supp).Shatters S := by
  classical
  constructor
  · intro h t ht
    obtain ⟨v, hv, hvS⟩ := h (fun i => decide (i ∈ t))
    refine ⟨supp v, mem_image.2 ⟨v, hv, rfl⟩, ?_⟩
    ext i
    simp only [mem_inter, supp, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨hi, hvi⟩
      have := hvS i hi
      rw [hvi] at this
      exact of_decide_eq_true this.symm
    · intro hi
      refine ⟨ht hi, ?_⟩
      rw [hvS i (ht hi)]
      exact decide_eq_true hi
  · intro h pat
    obtain ⟨u, hu, hSu⟩ := h (filter_subset (fun i => pat i = true) S)
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hu
    refine ⟨v, hv, fun i hi => ?_⟩
    have := congrArg (fun T => i ∈ T) hSu
    simp only [mem_inter, supp, mem_filter, mem_univ, true_and, eq_iff_iff] at this
    cases hvi : v i <;> cases hpi : pat i <;> simp_all

open Classical in
/-- **Lemma 19 (shattering).**  A family `Λ ⊆ {0,1}^K` shatters at least `|Λ|` subsets of `[K]`. -/
theorem card_le_card_shattered {K : ℕ} (Λ : Finset (Fin K → Bool)) :
    Λ.card ≤ (univ.filter (fun S => ShattersB Λ S)).card := by
  classical
  have h1 : Λ.card = (Λ.image supp).card :=
    (card_image_of_injective _ supp_injective).symm
  have h2 : (Λ.image supp).shatterer = univ.filter (fun S => ShattersB Λ S) := by
    ext S
    simp [shattersB_iff]
  rw [h1, ← h2]
  exact card_le_card_shatterer _

/-- **Lemma 19, second form.**  If `|Λ|` exceeds the number of subsets of `[K]` with at most `s`
elements, then `Λ` shatters a set of `s + 1` elements. -/
theorem exists_shattered {K : ℕ} (Λ : Finset (Fin K → Bool)) (s : ℕ)
    (hΛ : smallSets K s < Λ.card) :
    ∃ S : Finset (Fin K), S.card = s + 1 ∧ ShattersB Λ S := by
  classical
  by_contra hcon
  push Not at hcon
  have hsmall : ∀ S, ShattersB Λ S → S.card ≤ s := by
    intro S hS
    by_contra hlt
    push Not at hlt
    obtain ⟨S', hS'S, hS'⟩ := exists_subset_card_eq (show s + 1 ≤ S.card by omega)
    refine hcon S' hS' (fun pat => ?_)
    obtain ⟨v, hv, hvS⟩ := hS pat
    exact ⟨v, hv, fun i hi => hvS i (hS'S hi)⟩
  have h1 := card_le_card_shattered Λ
  have h2 : (univ.filter (fun S => ShattersB Λ S)).card ≤ smallSets K s := by
    unfold smallSets
    exact card_le_card (fun S hS => mem_filter.2 ⟨mem_univ _, hsmall S (mem_filter.1 hS).2⟩)
  omega

/-! ### Tails of binomial sums -/

/-- `x ^ K · #{S ⊆ [K] : |S| ≤ a} ≤ x ^ a (x + 1) ^ K` for `x ≥ 1`. -/
theorem smallSets_tail (K a x : ℕ) (hx : 1 ≤ x) :
    x ^ K * smallSets K a ≤ x ^ a * (x + 1) ^ K := by
  unfold smallSets
  have h4 : ∑ S : Finset (Fin K), (1 : ℕ) ^ S.card * x ^ (Fintype.card (Fin K) - S.card) =
      (1 + x) ^ Fintype.card (Fin K) := Fintype.sum_pow_mul_eq_add_pow (Fin K) 1 x
  simp only [Fintype.card_fin, one_pow, one_mul] at h4
  rw [Finset.card_eq_sum_ones, Finset.mul_sum]
  calc ∑ S ∈ (Finset.univ : Finset (Finset (Fin K))).filter (fun S => S.card ≤ a), x ^ K * 1
      ≤ ∑ S ∈ (Finset.univ : Finset (Finset (Fin K))).filter (fun S => S.card ≤ a),
          x ^ a * x ^ (K - S.card) := by
        apply Finset.sum_le_sum
        intro S hS
        have hS' : S.card ≤ a := (Finset.mem_filter.mp hS).2
        have hSK : S.card ≤ K := by
          simpa using Finset.card_le_univ S
        rw [mul_one, ← pow_add]
        exact Nat.pow_le_pow_right hx (by omega)
    _ ≤ ∑ S : Finset (Fin K), x ^ a * x ^ (K - S.card) :=
        Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    _ = x ^ a * (x + 1) ^ K := by rw [← Finset.mul_sum, h4, add_comm]

theorem smallSets_mono (K : ℕ) {a b : ℕ} (hab : a ≤ b) : smallSets K a ≤ smallSets K b := by
  unfold smallSets
  exact card_le_card (fun S hS => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.trans hab⟩)

/-- For `K = 64 u` with `u ≥ 1`: `(#{|S| ≤ K/4} + 1) · #{|S| ≤ u - 1} < 2 ^ K`.  This is the
inequality `2 ^ (0.812 K) · 2 ^ (0.117 K) < 2 ^ K` of the paper in integer form. -/
theorem tail_product (u : ℕ) (hu : 1 ≤ u) :
    (smallSets (64 * u) (64 * u / 4) + 1) * smallSets (64 * u) (u - 1) < 2 ^ (64 * u) := by
  set K := 64 * u with hK
  have hK4 : K / 4 = 16 * u := by omega
  have h1 := smallSets_tail K (K / 4) 3 (by norm_num)
  have h2 := smallSets_tail K (u - 1) 63 (by norm_num)
  have h2' : 63 ^ K * smallSets K (u - 1) ≤ 63 ^ u * 64 ^ K :=
    h2.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have hs1 : 1 ≤ smallSets K (K / 4) := smallSets_pos _ _
  rw [hK4] at h1 hs1 ⊢
  norm_num at h1
  -- per-unit numbers
  set A : ℕ := 3 ^ 16 * 4 ^ 64 * 63 * 64 ^ 64 with hA
  set B : ℕ := 2 ^ 64 * 3 ^ 64 * 63 ^ 64 with hB
  have hAB : 2 * A < B := by rw [hA, hB]; norm_num
  have hAB' : A ≤ B := by omega
  have hpow : 2 * A ^ u < B ^ u := by
    obtain ⟨v, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    calc 2 * A ^ (v + 1) = 2 * A * A ^ v := by ring
      _ < B * A ^ v := Nat.mul_lt_mul_of_pos_right hAB (by positivity)
      _ ≤ B * B ^ v := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hAB' v)
      _ = B ^ (v + 1) := by ring
  have eA : A ^ u = 3 ^ (16 * u) * 4 ^ K * 63 ^ u * 64 ^ K := by
    rw [hA, hK, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  have eB : B ^ u = 2 ^ K * 3 ^ K * 63 ^ K := by
    rw [hB, hK, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  set s1 := smallSets K (16 * u)
  set s2 := smallSets K (u - 1)
  have key : (2 * s1 * s2) * (3 ^ K * 63 ^ K) < 2 ^ K * (3 ^ K * 63 ^ K) := by
    calc (2 * s1 * s2) * (3 ^ K * 63 ^ K) = 2 * (3 ^ K * s1) * (63 ^ K * s2) := by ring
      _ ≤ 2 * (3 ^ (16 * u) * 4 ^ K) * (63 ^ u * 64 ^ K) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2'
      _ = 2 * A ^ u := by rw [eA]; ring
      _ < B ^ u := hpow
      _ = 2 ^ K * (3 ^ K * 63 ^ K) := by rw [eB]; ring
  have key' : 2 * s1 * s2 < 2 ^ K := Nat.lt_of_mul_lt_mul_right key
  calc (s1 + 1) * s2 ≤ (2 * s1) * s2 := Nat.mul_le_mul_right _ (by omega)
    _ < 2 ^ K := key'

end DepthThree

#print axioms DepthThree.card_le_card_shattered
#print axioms DepthThree.exists_shattered
#print axioms DepthThree.tail_product
