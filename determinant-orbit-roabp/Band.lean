module

public import Mathlib

@[expose] public section

/-!
# The band common to all large north-west diagrams, and the count `B_t`

Cells are pairs `(i, j)` of positive integers, `1 ≤ i, j ≤ d`.  A set of cells is a north-west
diagram if it is closed under moving a cell up or to the left.  We prove Lemma 20 of the paper:
if `1 ≤ t`, `2t ≤ d ≤ 4(t+1)` and the diagram has at least `dt` cells, then it contains the
cell `(i, t+1-j)` whenever `i ≤ j` or `8 (i - j) ≤ min(i, t+1-i)`.

We also define `B t`, the number of ordered pairs `(I, J)` of subsets of `{1, …, t}` whose
increasing listings, and those of their complements, satisfy `8 |i_m - j_m| ≤ min(i_m, t+1-i_m)`
(equation (1) of the paper), and prove `2^t ≤ B t ≤ binom (2t) t` and that every such pair has
both increasing matchings inside the band of every north-west diagram with at least `dt` cells.
-/

namespace DetOrbit

open Finset

/-- The `d × d` box of cells, `1`-indexed. -/
def box (d : ℕ) : Finset (ℕ × ℕ) := Icc 1 d ×ˢ Icc 1 d

/-- `D` is closed under moving cells up and to the left. -/
def IsNW (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ i j, (i, j) ∈ D → ∀ i' j', 1 ≤ i' → i' ≤ i → 1 ≤ j' → j' ≤ j → (i', j') ∈ D

/-- A north-west diagram missing the cell `(i, l)` misses the whole quadrant below and to the
right of it. -/
lemma card_add_quadrant_le {d : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box d) (hNW : IsNW D)
    {i l : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l) (hnot : (i, l) ∉ D) :
    D.card + (d + 1 - i) * (d + 1 - l) ≤ d * d := by
  classical
  set Q := Icc i d ×ˢ Icc l d
  have hQ : Q ⊆ box d :=
    product_subset_product (Icc_subset_Icc hi le_rfl) (Icc_subset_Icc hl le_rfl)
  have hdisj : Disjoint D Q := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ hab hQab
    simp only [Q, mem_product, mem_Icc] at hQab
    exact hnot (hNW a b hab i l hi hQab.1.1 hl hQab.2.1)
  have h := card_le_card (union_subset hD hQ)
  rw [card_union_of_disjoint hdisj] at h
  simpa [Q, box, card_product, Nat.card_Icc] using h

/-- The arithmetic of Lemma 20. -/
lemma band_arith {d t i j : ℕ} (h2t : 2 * t ≤ d) (hd : d ≤ 4 * (t + 1)) (hi : 1 ≤ i)
    (hit : i ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t) (ht : 1 ≤ t)
    (hband : i ≤ j ∨ 8 * (i - j) ≤ min i (t + 1 - i)) :
    d * d < d * t + (d + 1 - i) * (d + 1 - (t + 1 - j)) := by
  have e1 : ((d + 1 - i : ℕ) : ℤ) = (d : ℤ) + 1 - i := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have e2 : ((d + 1 - (t + 1 - j) : ℕ) : ℤ) = (d : ℤ) - t + j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  zify
  rw [e1, e2]
  -- the claim is `d (i - j - 1) < (i - 1) (t - j)`
  suffices h : (d : ℤ) * (i - j - 1) < (i - 1) * (t - j) by linarith
  by_cases hij : i ≤ j
  · have h1 : (0 : ℤ) ≤ (i - 1) * (t - j) := by
      apply mul_nonneg <;> omega
    have h2 : (d : ℤ) * (j - i) ≥ 0 := by
      apply mul_nonneg <;> omega
    linarith
  · have hji : j < i := by omega
    replace hband := hband.resolve_left hij
    obtain ⟨e, he⟩ : ∃ e, i = j + e := ⟨i - j, by omega⟩
    have hsub : i - j = e := by omega
    rw [hsub] at hband
    have hu : 8 * e ≤ i := le_trans hband (min_le_left _ _)
    have hv : 8 * e ≤ t + 1 - i := le_trans hband (min_le_right _ _)
    have htj : (t : ℤ) - j = ((t : ℤ) + 1 - i) - 1 + e := by omega
    have hij' : (i : ℤ) - j - 1 = e - 1 := by omega
    rw [htj, hij']
    generalize hu_def : (i : ℤ) = u at *
    generalize hv_def : (t : ℤ) + 1 - u = v at *
    have hu' : 8 * (e : ℤ) ≤ u := by omega
    have hv' : 8 * (e : ℤ) ≤ v := by omega
    have hd' : (d : ℤ) ≤ 4 * (u + v) := by omega
    have he0 : (0 : ℤ) ≤ e - 1 := by omega
    have step1 : (d : ℤ) * (e - 1) ≤ 4 * (u + v) * (e - 1) :=
      mul_le_mul_of_nonneg_right hd' he0
    have step2 : (u - 1) * v ≤ (u - 1) * (v - 1 + e) := by
      apply mul_le_mul_of_nonneg_left <;> omega
    rcases le_or_gt u v with huv | hvu
    · have F3 : (0 : ℤ) ≤ (u - 1) * (v - u) := by apply mul_nonneg <;> omega
      have F4 : (0 : ℤ) ≤ (u + v) * (u - 8 * e) := by apply mul_nonneg <;> omega
      linarith
    · have F3 : (0 : ℤ) ≤ v * (u - v - 1) := by apply mul_nonneg <;> omega
      have F4 : (0 : ℤ) ≤ (u + v) * (v - 8 * e) := by apply mul_nonneg <;> omega
      linarith

/-- **Lemma 20 (band cells).**  Let `1 ≤ t`, `2t ≤ d ≤ 4(t+1)` and let `D` be a north-west diagram
with at least `dt` cells.  For `1 ≤ i, j ≤ t`, the cell `(i, t+1-j)` lies in `D` whenever `i ≤ j`
or `8 (i - j) ≤ min(i, t+1-i)`. -/
theorem mem_of_band {d t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ d) (hd : d ≤ 4 * (t + 1))
    {D : Finset (ℕ × ℕ)} (hD : D ⊆ box d) (hNW : IsNW D) (hcard : d * t ≤ D.card)
    {i j : ℕ} (hi : 1 ≤ i) (hit : i ≤ t) (hj : 1 ≤ j) (hjt : j ≤ t)
    (hband : i ≤ j ∨ 8 * (i - j) ≤ min i (t + 1 - i)) : (i, t + 1 - j) ∈ D := by
  by_contra h
  have h1 := card_add_quadrant_le hD hNW hi (by omega : 1 ≤ t + 1 - j) h
  have h2 := band_arith h2t hd hi hit hj hjt ht hband
  omega

/-- Condition (1) of the paper for one pair of matched elements. -/
def BandOK (t a b : ℕ) : Prop := 8 * (if a ≤ b then b - a else a - b) ≤ min a (t + 1 - a)

instance (t a b : ℕ) : Decidable (BandOK t a b) := by unfold BandOK; infer_instance

/-- The increasing listing of a finite set of naturals. -/
def listing (I : Finset ℕ) : List ℕ := I.sort (· ≤ ·)

/-- `(I, J)` is counted by `B t`: the increasing matchings of `I` to `J` and of their complements
in `{1, …, t}` satisfy condition (1). -/
def BandPair (t : ℕ) (I J : Finset ℕ) : Prop :=
  List.Forall₂ (BandOK t) (listing I) (listing J) ∧
    List.Forall₂ (BandOK t) (listing (Icc 1 t \ I)) (listing (Icc 1 t \ J))

instance (t : ℕ) (I J : Finset ℕ) : Decidable (BandPair t I J) := by
  unfold BandPair; infer_instance

/-- `B t`: the number of ordered pairs of subsets of `{1, …, t}` counted by condition (1). -/
def B (t : ℕ) : ℕ :=
  (((Icc 1 t).powerset ×ˢ (Icc 1 t).powerset).filter fun p => BandPair t p.1 p.2).card

lemma bandOK_self (t a : ℕ) : BandOK t a a := by simp [BandOK]

/-- Pairs with `I = J` qualify, so `B t ≥ 2^t`. -/
theorem two_pow_le_B (t : ℕ) : 2 ^ t ≤ B t := by
  classical
  have h : ((Icc 1 t).powerset.map ⟨fun I => (I, I), fun a b h => congrArg Prod.fst h⟩) ⊆
      ((Icc 1 t).powerset ×ˢ (Icc 1 t).powerset).filter fun p => BandPair t p.1 p.2 := by
    intro p hp
    simp only [mem_map] at hp
    obtain ⟨I, hI, rfl⟩ := hp
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hI, hI⟩, ?_, ?_⟩
    · exact List.forall₂_same.mpr fun x _ => bandOK_self t x
    · exact List.forall₂_same.mpr fun x _ => bandOK_self t x
  have := card_le_card h
  rw [card_map, card_powerset, Nat.card_Icc, Nat.add_sub_cancel] at this
  exact this

/-- Pairs counted by `B t` have `|I| = |J|`, so `B t ≤ binom (2t) t`. -/
theorem B_le_choose (t : ℕ) : B t ≤ (2 * t).choose t := by
  classical
  have h : (((Icc 1 t).powerset ×ˢ (Icc 1 t).powerset).filter fun p => BandPair t p.1 p.2) ⊆
      ((Icc 1 t).powerset ×ˢ (Icc 1 t).powerset).filter fun p => p.1.card = p.2.card := by
    intro p hp
    rw [mem_filter] at hp ⊢
    refine ⟨hp.1, ?_⟩
    have := hp.2.1.length_eq
    simpa [listing, Finset.length_sort] using this
  refine le_trans (card_le_card h) (le_of_eq ?_)
  rw [← Nat.sum_range_choose_sq, card_filter, sum_product]
  have h1 : ∀ I ∈ (Icc 1 t).powerset,
      (∑ J ∈ (Icc 1 t).powerset, if I.card = J.card then 1 else 0) = t.choose I.card := by
    intro I _
    rw [← card_filter]
    have : ((Icc 1 t).powerset.filter fun J => I.card = J.card) =
        powersetCard I.card (Icc 1 t) := by
      ext J
      simp [mem_powersetCard, eq_comm]
    rw [this, card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
  rw [sum_congr rfl h1]
  have h2 := sum_powerset_apply_card (fun k => t.choose k) (x := Icc 1 t)
  rw [h2]
  simp [Nat.card_Icc, sq]

/-- Every pair counted by `B t` matches elements whose cells lie in the common band. -/
theorem band_cell_mem {d t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ d) (hd : d ≤ 4 * (t + 1))
    {D : Finset (ℕ × ℕ)} (hD : D ⊆ box d) (hNW : IsNW D) (hcard : d * t ≤ D.card)
    {a b : ℕ} (ha : a ∈ Icc 1 t) (hb : b ∈ Icc 1 t) (hab : BandOK t a b) :
    (a, t + 1 - b) ∈ D := by
  rw [mem_Icc] at ha hb
  refine mem_of_band ht h2t hd hD hNW hcard ha.1 ha.2 hb.1 hb.2 ?_
  by_cases h : a ≤ b
  · exact Or.inl h
  · right
    simpa [BandOK, h] using hab

/-- **Both matchings of a pair counted by `B t` lie in every large north-west diagram.**  If
`(I, J)` is counted by `B t`, `1 ≤ t`, `2t ≤ d ≤ 4(t+1)`, and `D` is a north-west diagram with at
least `dt` cells, then for the increasing matchings `i_m ↦ j_m` of `I` to `J` and of their
complements, every cell `(i_m, t+1-j_m)` lies in `D`. -/
theorem bandPair_cells_mem {d t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t ≤ d) (hd : d ≤ 4 * (t + 1))
    {D : Finset (ℕ × ℕ)} (hD : D ⊆ box d) (hNW : IsNW D) (hcard : d * t ≤ D.card)
    {I J : Finset ℕ} (hI : I ⊆ Icc 1 t) (hJ : J ⊆ Icc 1 t) (hIJ : BandPair t I J) :
    (∀ p ∈ List.zip (listing I) (listing J), (p.1, t + 1 - p.2) ∈ D) ∧
      (∀ p ∈ List.zip (listing (Icc 1 t \ I)) (listing (Icc 1 t \ J)),
        (p.1, t + 1 - p.2) ∈ D) := by
  have key : ∀ (l l' : List ℕ), List.Forall₂ (BandOK t) l l' → (∀ x ∈ l, x ∈ Icc 1 t) →
      (∀ x ∈ l', x ∈ Icc 1 t) → ∀ p ∈ List.zip l l', (p.1, t + 1 - p.2) ∈ D := by
    intro l l' h
    induction h with
    | nil => simp
    | @cons a b l l' hab _ ih =>
      intro hl hl' p hp
      rw [List.zip_cons_cons, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact band_cell_mem ht h2t hd hD hNW hcard (hl a (by simp)) (hl' b (by simp)) hab
      · exact ih (fun x hx => hl x (by simp [hx])) (fun x hx => hl' x (by simp [hx])) p hp
  refine ⟨key _ _ hIJ.1 ?_ ?_, key _ _ hIJ.2 ?_ ?_⟩
  · intro x hx
    exact hI ((Finset.mem_sort _).mp hx)
  · intro x hx
    exact hJ ((Finset.mem_sort _).mp hx)
  · intro x hx
    exact (mem_sdiff.mp ((Finset.mem_sort _).mp hx)).1
  · intro x hx
    exact (mem_sdiff.mp ((Finset.mem_sort _).mp hx)).1

end DetOrbit
