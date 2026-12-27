module

public import Mathlib
public import Band
public import Concentration

@[expose] public section

/-!
# Lemma `le:count`: lower bounds for `B_t`

`B_t ≥ 2^t` and `B_t ≥ 4^t / (12 · 4^{2K} √t)` with `K = 4096`.  For `t > 2K` we follow the paper:
masks inside the interior positions `K+1, …, t-K` with prefix/suffix deviations at most
`(K+k)/34` and global deviation at most `√m` are "good"; at least half of all `2^m` masks are good
(Hoeffding tail bounds of `Concentration.lean`, used for the global condition as well instead of
Chebyshev), Cauchy–Schwarz over the at most `3√m` sizes gives `4^m/(12√m)` equal-size pairs, and
every such pair is counted by `B t` (`bandPair_of_good`).
-/

namespace DetOrbit

open Finset Real

/-- The `i`-th element of the increasing listing of `S` has exactly `i + 1` elements of `S` at
or below it. -/
lemma card_filter_le_listing (S : Finset ℕ) (i : ℕ) (hi : i < (listing S).length) :
    (S.filter (· ≤ (listing S)[i])).card = i + 1 := by
  have hc : i < S.card := by simpa [listing] using hi
  set e := S.orderEmbOfFin rfl with he
  have hx : (listing S)[i] = e ⟨i, hc⟩ := by
    rw [he, orderEmbOfFin_apply]; rfl
  rw [hx]
  have : S.filter (· ≤ e ⟨i, hc⟩) = (Iic (⟨i, hc⟩ : Fin S.card)).map e.toEmbedding := by
    ext x
    simp only [mem_filter, mem_map, mem_Iic, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hxS, hxle⟩
      have : x ∈ Set.range e := by rw [he, range_orderEmbOfFin]; exact hxS
      obtain ⟨j, rfl⟩ := this
      exact ⟨j, e.le_iff_le.mp hxle, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, e.le_iff_le.mpr hj⟩
  rw [this, card_map, Fin.card_Iic]

/-- Two finite sets of the same size: if every pair of elements of equal rank satisfies `R`, the
increasing listings are related by `Forall₂ R`. -/
lemma forall₂_listing_of_rank (S S' : Finset ℕ) (hc : S.card = S'.card) (R : ℕ → ℕ → Prop)
    (h : ∀ x ∈ S, ∀ y ∈ S', (S.filter (· ≤ x)).card = (S'.filter (· ≤ y)).card → R x y) :
    List.Forall₂ R (listing S) (listing S') := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [listing, hc], fun i h1 h2 => ?_⟩
  apply h
  · exact (mem_sort _).mp (List.get_mem _ _)
  · exact (mem_sort _).mp (List.get_mem _ _)
  · simp only [List.get_eq_getElem]
    rw [card_filter_le_listing S i h1, card_filter_le_listing S' i h2]

/-- Condition (1) from its real form. -/
lemma bandOK_of_real {t x y : ℕ} (hx : x ≤ t) (h1 : 8 * |(x : ℝ) - y| ≤ x)
    (h2 : 8 * |(x : ℝ) - y| ≤ (t : ℝ) + 1 - x) : BandOK t x y := by
  unfold BandOK
  rw [le_min_iff]
  have ht : ((t + 1 - x : ℕ) : ℝ) = (t : ℝ) + 1 - x := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  split_ifs with hxy
  · have e : ((y - x : ℕ) : ℝ) = (y : ℝ) - x := by rw [Nat.cast_sub hxy]
    have ha : |(x : ℝ) - y| = y - x := by
      rw [abs_sub_comm, abs_of_nonneg]; have : (x : ℝ) ≤ y := by exact_mod_cast hxy
      linarith
    constructor
    · have : ((8 * (y - x) : ℕ) : ℝ) ≤ x := by push_cast [e]; linarith
      exact_mod_cast this
    · have : ((8 * (y - x) : ℕ) : ℝ) ≤ ((t + 1 - x : ℕ) : ℝ) := by push_cast [e, ht]; linarith
      exact_mod_cast this
  · have hyx : y ≤ x := by omega
    have e : ((x - y : ℕ) : ℝ) = (x : ℝ) - y := by rw [Nat.cast_sub hyx]
    have ha : |(x : ℝ) - y| = x - y := by
      rw [abs_of_nonneg]; have : (y : ℝ) ≤ x := by exact_mod_cast hyx
      linarith
    constructor
    · have : ((8 * (x - y) : ℕ) : ℝ) ≤ x := by push_cast [e]; linarith
      exact_mod_cast this
    · have : ((8 * (x - y) : ℕ) : ℝ) ≤ ((t + 1 - x : ℕ) : ℝ) := by push_cast [e, ht]; linarith
      exact_mod_cast this

/-- The arithmetic core of the matching estimate: two positions whose matched counts deviate
from the mean by at most `1/34` of the position are within `1/8` of the first position. -/
lemma core_arith {x y a b K : ℝ} (h1 : |a - (x - K) / 2| ≤ x / 34)
    (h2 : |b - (y - K) / 2| ≤ y / 34) (h3 : a = b ∨ a - b = x - y) : 8 * |x - y| ≤ x := by
  rw [abs_le] at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, h2b⟩ := h2
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (by linarith)]
    rcases h3 with h3 | h3 <;> linarith
  · rw [abs_of_nonpos (by linarith)]
    rcases h3 with h3 | h3 <;> linarith

lemma cast_eq_of_add {a b c : ℕ} (h : a + b = c) : (a : ℝ) = c - b := by
  have : (a : ℝ) + b = c := by exact_mod_cast h
  linarith

/-- The interior positions `K+1, …, t-K`. -/
def inner (K t : ℕ) : Finset ℕ := Icc (K + 1) (t - K)

/-- The prefix and suffix deviation conditions on a mask `T ⊆ inner K t`. -/
def Good (K t : ℕ) (T : Finset ℕ) : Prop :=
  (∀ k ∈ Icc 1 (t - 2 * K), |((T ∩ Icc (K + 1) (K + k)).card : ℝ) - k / 2| ≤ (K + k) / 34) ∧
  (∀ k ∈ Icc 1 (t - 2 * K),
    |((T ∩ Icc (t - K + 1 - k) (t - K)).card : ℝ) - k / 2| ≤ (K + k) / 34)

section Deduction

variable {K t : ℕ}

lemma prefix_bound (hKt : 2 * K < t) {T : Finset ℕ} (g : Good K t T) {x : ℕ}
    (hx1 : K + 1 ≤ x) (hx2 : x ≤ t - K) :
    |((T ∩ Icc (K + 1) x).card : ℝ) - ((x : ℝ) - K) / 2| ≤ (x : ℝ) / 34 := by
  have h := g.1 (x - K) (by rw [mem_Icc]; omega)
  have e1 : K + (x - K) = x := by omega
  rw [e1, cast_eq_of_add (show x - K + K = x by omega)] at h
  convert h using 2; ring

lemma suffix_bound (hKt : 2 * K < t) {T : Finset ℕ} (g : Good K t T) {x : ℕ}
    (hx1 : K + 1 ≤ x) (hx2 : x ≤ t - K) :
    |((T ∩ Icc x (t - K)).card : ℝ) - (((t : ℝ) + 1 - x) - K) / 2| ≤ ((t : ℝ) + 1 - x) / 34 := by
  have h := g.2 (t - K + 1 - x) (by rw [mem_Icc]; omega)
  have e1 : t - K + 1 - (t - K + 1 - x) = x := by omega
  rw [e1, cast_eq_of_add (show t - K + 1 - x + (x + K) = t + 1 by omega)] at h
  push_cast at h
  convert h using 2 <;> ring

lemma split_card {T : Finset ℕ} (hT : T ⊆ inner K t) {x : ℕ} (hx1 : K + 1 ≤ x)
    (hx2 : x ≤ t - K) :
    (T ∩ Icc (K + 1) x).card + (T ∩ Icc x (t - K)).card = T.card + if x ∈ T then 1 else 0 := by
  rw [← card_union_add_card_inter]
  have hu : (T ∩ Icc (K + 1) x) ∪ (T ∩ Icc x (t - K)) = T := by
    ext z
    simp only [mem_union, mem_inter, mem_Icc]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro hz
      have := hT hz
      simp only [inner, mem_Icc] at this
      by_cases hzx : z ≤ x
      · exact Or.inl ⟨hz, this.1, hzx⟩
      · exact Or.inr ⟨hz, by omega, this.2⟩
  have hi : (T ∩ Icc (K + 1) x) ∩ (T ∩ Icc x (t - K)) = T ∩ {x} := by
    ext z
    simp only [mem_inter, mem_Icc, mem_singleton]
    constructor
    · rintro ⟨⟨h1, _, h2⟩, ⟨_, h3, _⟩⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hx1, le_rfl⟩, ⟨h1, le_rfl, hx2⟩⟩
  rw [hu, hi]
  split_ifs with h
  · rw [inter_singleton_of_mem h, card_singleton]
  · rw [inter_singleton_of_notMem h, card_empty]

lemma filter_le_eq_inter {T : Finset ℕ} (hT : T ⊆ inner K t) (x : ℕ) :
    T.filter (· ≤ x) = T ∩ Icc (K + 1) x := by
  ext z
  simp only [mem_filter, mem_inter, mem_Icc]
  constructor
  · rintro ⟨hz, h⟩
    have := hT hz
    simp only [inner, mem_Icc] at this
    exact ⟨hz, this.1, h⟩
  · rintro ⟨hz, _, h⟩; exact ⟨hz, h⟩

lemma mem_inner_bounds {T : Finset ℕ} (hT : T ⊆ inner K t) {x : ℕ} (hx : x ∈ T) :
    K + 1 ≤ x ∧ x ≤ t - K := by
  have := hT hx
  simpa [inner] using this

lemma compl_rank {T : Finset ℕ} (hT : T ⊆ Icc 1 t) {x : ℕ} (hx : x ≤ t) :
    ((Icc 1 t \ T).filter (· ≤ x)).card + (T.filter (· ≤ x)).card = x := by
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint)]
  have : (Icc 1 t \ T).filter (· ≤ x) ∪ T.filter (· ≤ x) = Icc 1 x := by
    ext z
    simp only [mem_union, mem_filter, mem_sdiff, mem_Icc]
    constructor
    · rintro (⟨⟨⟨h1, _⟩, _⟩, h3⟩ | ⟨hz, h3⟩)
      · exact ⟨h1, h3⟩
      · have := hT hz; rw [mem_Icc] at this; exact ⟨this.1, h3⟩
    · rintro ⟨h1, h3⟩
      by_cases hz : z ∈ T
      · exact Or.inr ⟨hz, h3⟩
      · exact Or.inl ⟨⟨⟨h1, by omega⟩, hz⟩, h3⟩
  rw [this, Nat.card_Icc]; omega

/-- Where a non-element of a mask can sit, and what its rank data look like. -/
lemma region {T : Finset ℕ} (hT : T ⊆ inner K t) {x : ℕ}
    (hx : x ∈ Icc 1 t \ T) :
    (x ≤ K ∧ (T.filter (· ≤ x)).card = 0) ∨
    (K + 1 ≤ x ∧ x ≤ t - K ∧ (T.filter (· ≤ x)).card = (T ∩ Icc (K + 1) x).card ∧
      (T ∩ Icc (K + 1) x).card + (T ∩ Icc x (t - K)).card = T.card ∧
      (T ∩ Icc (K + 1) x).card + K + 1 ≤ x ∧ x + (T ∩ Icc x (t - K)).card ≤ t - K) ∨
    (t - K + 1 ≤ x ∧ (T.filter (· ≤ x)).card = T.card) := by
  rw [mem_sdiff, mem_Icc] at hx
  obtain ⟨⟨hx1, hxt⟩, hxT⟩ := hx
  by_cases hA : x ≤ K
  · left
    refine ⟨hA, ?_⟩
    rw [card_eq_zero, filter_eq_empty_iff]
    intro z hz
    have := mem_inner_bounds hT hz
    omega
  by_cases hC : t - K + 1 ≤ x
  · right; right
    refine ⟨hC, ?_⟩
    rw [filter_true_of_mem]
    intro z hz
    have := mem_inner_bounds hT hz
    omega
  right; left
  have hx1' : K + 1 ≤ x := by omega
  have hx2' : x ≤ t - K := by omega
  have hs := split_card hT hx1' hx2'
  simp only [hxT, ↓reduceIte, add_zero] at hs
  have hu : T ∩ Icc (K + 1) x ⊆ Icc (K + 1) (x - 1) := by
    intro z hz
    rw [mem_inter, mem_Icc] at hz
    rw [mem_Icc]
    have : z ≠ x := fun h => hxT (h ▸ hz.1)
    omega
  have hw : T ∩ Icc x (t - K) ⊆ Icc (x + 1) (t - K) := by
    intro z hz
    rw [mem_inter, mem_Icc] at hz
    rw [mem_Icc]
    have : z ≠ x := fun h => hxT (h ▸ hz.1)
    omega
  have h1 := card_le_card hu
  have h2 := card_le_card hw
  rw [Nat.card_Icc] at h1 h2
  refine ⟨hx1', hx2', by rw [filter_le_eq_inter hT], hs, by omega, by omega⟩

/-- **Good masks of equal size form a pair counted by `B t`.** -/
theorem bandPair_of_good (hKt : 2 * K < t) {I J : Finset ℕ} (hI : I ⊆ inner K t)
    (hJ : J ⊆ inner K t) (hc : I.card = J.card) (gI : Good K t I) (gJ : Good K t J) :
    BandPair t I J := by
  have hIt : I ⊆ Icc 1 t := fun x hx => by
    have := mem_inner_bounds hI hx; rw [mem_Icc]; omega
  have hJt : J ⊆ Icc 1 t := fun x hx => by
    have := mem_inner_bounds hJ hx; rw [mem_Icc]; omega
  have hcardI : I.card ≤ t - 2 * K := by
    have := card_le_card hI
    rw [inner, Nat.card_Icc] at this
    omega
  constructor
  · refine forall₂_listing_of_rank I J hc _ ?_
    intro x hx y hy hr
    rw [filter_le_eq_inter hI, filter_le_eq_inter hJ] at hr
    obtain ⟨hx1, hx2⟩ := mem_inner_bounds hI hx
    obtain ⟨hy1, hy2⟩ := mem_inner_bounds hJ hy
    have sx := split_card hI hx1 hx2
    simp only [hx, ↓reduceIte] at sx
    have sy := split_card hJ hy1 hy2
    simp only [hy, ↓reduceIte] at sy
    have hw : (I ∩ Icc x (t - K)).card = (J ∩ Icc y (t - K)).card := by omega
    apply bandOK_of_real (by omega)
    · exact core_arith (prefix_bound hKt gI hx1 hx2) (prefix_bound hKt gJ hy1 hy2)
        (Or.inl (by exact_mod_cast hr))
    · have := core_arith (suffix_bound hKt gI hx1 hx2) (suffix_bound hKt gJ hy1 hy2)
        (Or.inl (by exact_mod_cast hw))
      rwa [show ((t : ℝ) + 1 - x) - ((t : ℝ) + 1 - y) = -((x : ℝ) - y) by ring, abs_neg] at this
  · refine forall₂_listing_of_rank _ _ (by
      rw [card_sdiff_of_subset hIt, card_sdiff_of_subset hJt, hc]) _ ?_
    intro x hx y hy hr
    have hxt : x ≤ t := (mem_Icc.mp (mem_sdiff.mp hx).1).2
    have hyt : y ≤ t := (mem_Icc.mp (mem_sdiff.mp hy).1).2
    have rx := compl_rank hIt hxt
    have ry := compl_rank hJt hyt
    rcases region hI hx with ⟨a1, a2⟩ | ⟨b1, b2, b3, b4, b5, b6⟩ | ⟨c1, c2⟩ <;>
      rcases region hJ hy with ⟨a1', a2'⟩ | ⟨b1', b2', b3', b4', b5', b6'⟩ | ⟨c1', c2'⟩
    · obtain rfl : x = y := by omega
      exact bandOK_self t x
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · apply bandOK_of_real hxt
      · refine core_arith (prefix_bound hKt gI b1 b2) (prefix_bound hKt gJ b1' b2') (Or.inr ?_)
        have : ((I ∩ Icc (K + 1) x).card : ℝ) + y = (J ∩ Icc (K + 1) y).card + x := by
          exact_mod_cast (by omega : (I ∩ Icc (K + 1) x).card + y = (J ∩ Icc (K + 1) y).card + x)
        linarith
      · have := core_arith (suffix_bound hKt gI b1 b2) (suffix_bound hKt gJ b1' b2') (Or.inr (by
          have : ((I ∩ Icc x (t - K)).card : ℝ) + x = (J ∩ Icc y (t - K)).card + y := by
            exact_mod_cast (by omega : (I ∩ Icc x (t - K)).card + x = (J ∩ Icc y (t - K)).card + y)
          linarith))
        rwa [show ((t : ℝ) + 1 - x) - ((t : ℝ) + 1 - y) = -((x : ℝ) - y) by ring, abs_neg] at this
    · exfalso; omega
    · exfalso; omega
    · exfalso; omega
    · obtain rfl : x = y := by omega
      exact bandOK_self t x

end Deduction

section Counting

lemma inner_card (K t : ℕ) : (inner K t).card = t - 2 * K := by
  rw [inner, Nat.card_Icc]; omega

/-- Summing the prefix tail bounds over all prefix lengths. -/
lemma tail_sum (K m : ℕ) :
    ∑ k ∈ Icc 1 m, exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) ≤ exp (-(4 * K) / 1156) * 579 := by
  set r := exp (-(2 / 1156)) with hr
  have hr0 : 0 ≤ r := (exp_pos _).le
  have hr1 : r ≤ 578 / 579 := by
    have h := add_one_le_exp (2 / 1156 : ℝ)
    have h2 : r * exp (2 / 1156) = 1 := by rw [hr, ← exp_add]; simp
    nlinarith [exp_pos (2 / 1156 : ℝ)]
  have hterm : ∀ k ∈ Icc 1 m,
      exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) ≤ exp (-(4 * K) / 1156) * r ^ k := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (mem_Icc.mp hk).1
    have hk0 : (0 : ℝ) < k := by linarith
    rw [hr, ← exp_nat_mul, ← exp_add]
    apply exp_le_exp.mpr
    have e : -2 * (((K : ℝ) + k) / 34) ^ 2 / k =
        -(4 * K) / 1156 + k * (-(2 / 1156)) - 2 * (K : ℝ) ^ 2 / (1156 * k) := by
      field_simp; ring
    rw [e]
    have : 0 ≤ 2 * (K : ℝ) ^ 2 / (1156 * k) := by positivity
    linarith
  calc ∑ k ∈ Icc 1 m, exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k)
      ≤ ∑ k ∈ Icc 1 m, exp (-(4 * K) / 1156) * r ^ k := sum_le_sum hterm
    _ = exp (-(4 * K) / 1156) * ∑ k ∈ Icc 1 m, r ^ k := by rw [mul_sum]
    _ ≤ exp (-(4 * K) / 1156) * 579 := by
      gcongr
      calc ∑ k ∈ Icc 1 m, r ^ k ≤ ∑ k ∈ Ico 0 (m + 1), r ^ k :=
            sum_le_sum_of_subset_of_nonneg
              (by intro k; simp only [mem_Icc, mem_Ico]; omega)
              (fun _ _ _ => pow_nonneg hr0 _)
        _ ≤ r ^ 0 / (1 - r) := geom_sum_Ico_le_of_lt_one hr0 (by linarith)
        _ ≤ 579 := by rw [pow_zero, div_le_iff₀ (by linarith)]; linarith

lemma numerics : 4 * (exp (-(4 * 4096) / 1156) * 579) + 2 * exp (-2) ≤ 1 / 2 := by
  have e1 : (2.7 : ℝ) ≤ exp 1 := (exp_one_gt_d9).le.trans' (by norm_num)
  have h14 : (2.7 : ℝ) ^ 14 ≤ exp 14 := by
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) e1 _
  have h2 : (2.7 : ℝ) ^ 2 ≤ exp 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) e1 _
  have ha : exp (-(4 * 4096) / 1156) ≤ exp (-14) := exp_le_exp.mpr (by norm_num)
  have hb : exp (-14) ≤ 1 / 2.7 ^ 14 := by
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h14
  have hc : exp (-2) ≤ 1 / 2.7 ^ 2 := by
    rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by positivity) h2
  have : (4 : ℝ) * (1 / 2.7 ^ 14 * 579) + 2 * (1 / 2.7 ^ 2) ≤ 1 / 2 := by norm_num
  nlinarith

/-- A good mask additionally satisfying the global size condition. -/
def GoodG (K t : ℕ) (T : Finset ℕ) : Prop :=
  Good K t T ∧ |(T.card : ℝ) - ((t - 2 * K : ℕ) : ℝ) / 2| ≤ √((t - 2 * K : ℕ) : ℝ)

open Classical in
/-- At least half of the masks are good. -/
theorem card_goodG_ge {K t : ℕ} (hK : K = 4096) (ht : 2 * K < t) :
    (2 : ℝ) ^ (t - 2 * K) / 2 ≤ ((inner K t).powerset.filter (GoodG K t)).card := by
  set m := t - 2 * K with hm
  set G := inner K t with hGdef
  have hG : G.card = m := inner_card _ _
  have hm0 : 0 < m := by omega
  set pre : ℕ → Finset (Finset ℕ) := fun k => G.powerset.filter fun T =>
    ((K : ℝ) + k) / 34 ≤ |((T ∩ Icc (K + 1) (K + k)).card : ℝ) - (k : ℝ) / 2| with hpre
  set suf : ℕ → Finset (Finset ℕ) := fun k => G.powerset.filter fun T =>
    ((K : ℝ) + k) / 34 ≤ |((T ∩ Icc (t - K + 1 - k) (t - K)).card : ℝ) - (k : ℝ) / 2|
    with hsuf
  set glob := G.powerset.filter fun T => √(m : ℝ) ≤ |((T ∩ G).card : ℝ) - (m : ℝ) / 2|
    with hglob
  have hpreb : ∀ k ∈ Icc 1 m,
      ((pre k).card : ℝ) ≤ 2 * 2 ^ m * exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    have hPG : Icc (K + 1) (K + k) ⊆ G := Icc_subset_Icc le_rfl (by omega)
    have := card_powerset_dev_le G _ hPG k (by rw [Nat.card_Icc]; omega) (by omega)
      (z := ((K : ℝ) + k) / 34) (by positivity)
    rw [hG] at this
    convert this
  have hsufb : ∀ k ∈ Icc 1 m,
      ((suf k).card : ℝ) ≤ 2 * 2 ^ m * exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) := by
    intro k hk
    have hk' := mem_Icc.mp hk
    have hPG : Icc (t - K + 1 - k) (t - K) ⊆ G := Icc_subset_Icc (by omega) le_rfl
    have := card_powerset_dev_le G _ hPG k (by rw [Nat.card_Icc]; omega) (by omega)
      (z := ((K : ℝ) + k) / 34) (by positivity)
    rw [hG] at this
    convert this
  have hglobb : (glob.card : ℝ) ≤ 2 * 2 ^ m * exp (-2) := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    have := card_powerset_dev_le G G subset_rfl m hG hm0 (z := √(m : ℝ)) (by positivity)
    rw [hG, sq_sqrt hmR.le, show -2 * (m : ℝ) / m = -2 by field_simp] at this
    convert this
  have hcover : G.powerset.filter (fun T => ¬ GoodG K t T) ⊆
      ((Icc 1 m).biUnion pre ∪ (Icc 1 m).biUnion suf) ∪ glob := by
    intro T hT
    rw [mem_filter] at hT
    obtain ⟨hTG, hT⟩ := hT
    have hTG' : T ⊆ G := mem_powerset.mp hTG
    simp only [GoodG, Good, not_and_or, not_forall, not_le, exists_prop] at hT
    simp only [mem_union, mem_biUnion]
    rcases hT with (⟨k, hk, h⟩ | ⟨k, hk, h⟩) | h
    · left; left; exact ⟨k, hk, mem_filter.mpr ⟨hTG, h.le⟩⟩
    · left; right; exact ⟨k, hk, mem_filter.mpr ⟨hTG, h.le⟩⟩
    · right
      refine mem_filter.mpr ⟨hTG, ?_⟩
      rw [inter_eq_left.mpr hTG']
      exact h.le
  have hsplit := card_filter_add_card_filter_not (s := G.powerset) (GoodG K t)
  rw [card_powerset, hG] at hsplit
  have hbad : (((G.powerset.filter fun T => ¬ GoodG K t T).card : ℕ) : ℝ) ≤
      2 * 2 ^ m * (2 * (exp (-(4 * K) / 1156) * 579)) + 2 * 2 ^ m * exp (-2) := by
    have h1 := card_le_card hcover
    have h2 : (((((Icc 1 m).biUnion pre ∪ (Icc 1 m).biUnion suf) ∪ glob).card : ℕ) : ℝ) ≤
        ∑ k ∈ Icc 1 m, ((pre k).card : ℝ) + ∑ k ∈ Icc 1 m, ((suf k).card : ℝ) + glob.card := by
      have a1 := card_union_le ((Icc 1 m).biUnion pre ∪ (Icc 1 m).biUnion suf) glob
      have a2 := card_union_le ((Icc 1 m).biUnion pre) ((Icc 1 m).biUnion suf)
      have a3 := card_biUnion_le (s := Icc 1 m) (t := pre)
      have a4 := card_biUnion_le (s := Icc 1 m) (t := suf)
      have : (((Icc 1 m).biUnion pre ∪ (Icc 1 m).biUnion suf) ∪ glob).card ≤
          ∑ k ∈ Icc 1 m, (pre k).card + ∑ k ∈ Icc 1 m, (suf k).card + glob.card := by omega
      exact_mod_cast this
    have h3 : ∑ k ∈ Icc 1 m, ((pre k).card : ℝ) ≤ 2 * 2 ^ m * (exp (-(4 * K) / 1156) * 579) := by
      calc ∑ k ∈ Icc 1 m, ((pre k).card : ℝ)
          ≤ ∑ k ∈ Icc 1 m, 2 * 2 ^ m * exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) :=
            sum_le_sum hpreb
        _ = 2 * 2 ^ m * ∑ k ∈ Icc 1 m, exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) := by
            rw [mul_sum]
        _ ≤ _ := by
            gcongr
            exact tail_sum K m
    have h4 : ∑ k ∈ Icc 1 m, ((suf k).card : ℝ) ≤ 2 * 2 ^ m * (exp (-(4 * K) / 1156) * 579) := by
      calc ∑ k ∈ Icc 1 m, ((suf k).card : ℝ)
          ≤ ∑ k ∈ Icc 1 m, 2 * 2 ^ m * exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) :=
            sum_le_sum hsufb
        _ = 2 * 2 ^ m * ∑ k ∈ Icc 1 m, exp (-2 * (((K : ℝ) + k) / 34) ^ 2 / k) := by
            rw [mul_sum]
        _ ≤ _ := by
            gcongr
            exact tail_sum K m
    have h1' : (((G.powerset.filter fun T => ¬ GoodG K t T).card : ℕ) : ℝ) ≤
        (((((Icc 1 m).biUnion pre ∪ (Icc 1 m).biUnion suf) ∪ glob).card : ℕ) : ℝ) := by
      exact_mod_cast h1
    linarith
  have hsplitR : ((G.powerset.filter (GoodG K t)).card : ℝ) +
      ((G.powerset.filter fun T => ¬ GoodG K t T).card : ℝ) = 2 ^ m := by
    exact_mod_cast hsplit
  have hnum : 4 * (exp (-(4 * (K : ℝ)) / 1156) * 579) + 2 * exp (-2) ≤ 1 / 2 := by
    rw [hK]; push_cast; exact numerics
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

/-- Cauchy–Schwarz over the sizes: `|𝒢|² ≤ |W| · #{(I, J) ∈ 𝒢² : |I| = |J|}` when all sizes of
members of `𝒢` lie in `W`. -/
lemma sq_card_le_pairs (Gd : Finset (Finset ℕ)) (W : Finset ℕ) (hW : ∀ T ∈ Gd, T.card ∈ W) :
    (Gd.card : ℝ) ^ 2 ≤ W.card * ((Gd ×ˢ Gd).filter fun p => p.1.card = p.2.card).card := by
  set g : ℕ → ℕ := fun c => (Gd.filter fun T => T.card = c).card with hg
  have h1 : Gd.card = ∑ c ∈ W, g c := card_eq_sum_card_fiberwise hW
  have h2 : ((Gd ×ˢ Gd).filter fun p => p.1.card = p.2.card).card = ∑ c ∈ W, g c ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : Finset ℕ × Finset ℕ => p.1.card) (t := W)]
    · refine sum_congr rfl fun c _ => ?_
      rw [hg, sq, ← card_product]
      congr 1
      ext ⟨I, J⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨hI, hJ⟩, he⟩, rfl⟩; exact ⟨⟨hI, rfl⟩, ⟨hJ, he.symm⟩⟩
      · rintro ⟨⟨hI, rfl⟩, ⟨hJ, he⟩⟩; exact ⟨⟨⟨hI, hJ⟩, he.symm⟩, rfl⟩
    · intro p hp
      rw [coe_filter] at hp
      exact hW _ (mem_product.mp hp.1).1
  rw [h1, h2]
  push_cast
  exact sq_sum_le_card_mul_sum_sq

/-- A set of naturals within distance `r` of a real `a` has at most `2r + 1` elements. -/
lemma card_window_le (W : Finset ℕ) (a r : ℝ) (hr : 0 ≤ r) (h : ∀ c ∈ W, |(c : ℝ) - a| ≤ r) :
    (W.card : ℝ) ≤ 2 * r + 1 := by
  rcases W.eq_empty_or_nonempty with hW | hW
  · rw [hW, card_empty, Nat.cast_zero]; linarith
  have hsub : W ⊆ Icc (W.min' hW) (W.max' hW) := fun c hc =>
    mem_Icc.mpr ⟨min'_le _ _ hc, le_max' _ _ hc⟩
  have hle : W.min' hW ≤ W.max' hW := min'_le _ _ (max'_mem _ _)
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hcR : (W.card : ℝ) ≤ (W.max' hW : ℝ) + 1 - W.min' hW := by
    have : W.card + W.min' hW ≤ W.max' hW + 1 := by omega
    have : (W.card : ℝ) + W.min' hW ≤ W.max' hW + 1 := by exact_mod_cast this
    linarith
  have ha := abs_le.mp (h _ (min'_mem W hW))
  have hb := abs_le.mp (h _ (max'_mem W hW))
  linarith [ha.1, hb.2]

/-- The main estimate for `t > 2K`. -/
theorem B_ge_large {K t : ℕ} (hK : K = 4096) (ht : 2 * K < t) :
    (4 : ℝ) ^ (t - 2 * K) / (12 * √((t - 2 * K : ℕ) : ℝ)) ≤ (B t : ℝ) := by
  classical
  set m := t - 2 * K with hm
  have hm0 : 0 < m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hsq1 : (1 : ℝ) ≤ √(m : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt hmR
  set Gd := (inner K t).powerset.filter (GoodG K t) with hGd
  set W := Gd.image card with hW
  have hGdc := card_goodG_ge hK ht
  rw [← hm] at hGdc
  have hcs := sq_card_le_pairs Gd W (fun T hT => mem_image_of_mem _ hT)
  have hWc : (W.card : ℝ) ≤ 3 * √(m : ℝ) := by
    have := card_window_le W ((m : ℝ) / 2) (√(m : ℝ)) (sqrt_nonneg _) (by
      intro c hc
      rw [hW, mem_image] at hc
      obtain ⟨T, hT, rfl⟩ := hc
      rw [hGd, mem_filter] at hT
      exact hT.2.2)
    linarith
  have hpairs : ((Gd ×ˢ Gd).filter fun p => p.1.card = p.2.card).card ≤ B t := by
    unfold B
    apply card_le_card
    intro p hp
    simp only [mem_filter, mem_product, hGd, mem_powerset] at hp
    obtain ⟨⟨⟨hI, gI⟩, ⟨hJ, gJ⟩⟩, hc⟩ := hp
    have hsub : inner K t ⊆ Icc 1 t := Icc_subset_Icc (by omega) (by omega)
    simp only [mem_filter, mem_product, mem_powerset]
    exact ⟨⟨hI.trans hsub, hJ.trans hsub⟩, bandPair_of_good ht hI hJ hc gI.1 gJ.1⟩
  have hpairsR : (((Gd ×ˢ Gd).filter fun p => p.1.card = p.2.card).card : ℝ) ≤ B t := by
    exact_mod_cast hpairs
  set N := (((Gd ×ˢ Gd).filter fun p => p.1.card = p.2.card).card : ℝ)
  have hpos : 0 < √(m : ℝ) := by linarith
  have h4 : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2m : (0 : ℝ) ≤ 2 ^ m / 2 := by positivity
  have hsqG : ((2 : ℝ) ^ m / 2) ^ 2 ≤ (Gd.card : ℝ) ^ 2 := pow_le_pow_left₀ h2m hGdc 2
  have hN0 : 0 ≤ N := by positivity
  have : ((2 : ℝ) ^ m / 2) ^ 2 ≤ 3 * √(m : ℝ) * N :=
    hsqG.trans (hcs.trans (mul_le_mul_of_nonneg_right hWc hN0))
  rw [div_le_iff₀ (by positivity), h4]
  nlinarith

/-- **Lemma `le:count` (lower bounds for `B_t`).**  `2^t ≤ B_t` for all `t`. -/
theorem two_pow_le_B' (t : ℕ) : 2 ^ t ≤ B t := two_pow_le_B t

/-- **Lemma `le:count` (lower bounds for `B_t`).**  For `t ≥ 1`,
`B_t ≥ 4^t / (12 · 4^{2K} · √t)` with `K = 4096`. -/
theorem B_ge (t : ℕ) (ht : 1 ≤ t) : (4 : ℝ) ^ t / (12 * 4 ^ 8192 * Real.sqrt t) ≤ (B t : ℝ) := by
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hsq1 : (1 : ℝ) ≤ √(t : ℝ) := by rw [show (1 : ℝ) = √1 by simp]; exact sqrt_le_sqrt htR
  suffices key : ∀ K : ℕ, K = 4096 → (4 : ℝ) ^ t / (12 * 4 ^ (2 * K) * √(t : ℝ)) ≤ B t from
    key 4096 rfl
  intro K hK
  have hX : (0 : ℝ) < 4 ^ (2 * K) := by positivity
  by_cases hsmall : t ≤ 2 * K
  · have h1 : (4 : ℝ) ^ t / (12 * 4 ^ (2 * K) * √(t : ℝ)) ≤ 4 ^ t / 4 ^ (2 * K) := by
      apply div_le_div_of_nonneg_left (by positivity) hX
      nlinarith
    have h2 : (4 : ℝ) ^ t / 4 ^ (2 * K) ≤ 2 ^ t := by
      rw [div_le_iff₀ hX]
      have e : (4 : ℝ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
      have h3 : (2 : ℝ) ^ t ≤ 4 ^ (2 * K) :=
        (pow_le_pow_right₀ (by norm_num) hsmall).trans
          (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      rw [e]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    have h3 : (2 : ℝ) ^ t ≤ B t := by exact_mod_cast two_pow_le_B t
    linarith
  · have ht' : 2 * K < t := by omega
    have hL := B_ge_large hK ht'
    set m := t - 2 * K with hm
    have hmt : (m : ℝ) ≤ t := by exact_mod_cast Nat.sub_le t _
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
    have hsqm : 0 < √(m : ℝ) := sqrt_pos.mpr (by linarith)
    have e : (4 : ℝ) ^ t = 4 ^ m * 4 ^ (2 * K) := by rw [← pow_add]; congr 1; omega
    calc (4 : ℝ) ^ t / (12 * 4 ^ (2 * K) * √(t : ℝ)) = 4 ^ m / (12 * √(t : ℝ)) := by
          rw [e]; field_simp
      _ ≤ 4 ^ m / (12 * √(m : ℝ)) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity)
          have := sqrt_le_sqrt hmt
          linarith
      _ ≤ B t := hL

end Counting

end DetOrbit

