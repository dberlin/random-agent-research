module

public import MaryBlocks
public import MaryInterpolation

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace MarySensitivity

variable {n k l : ℕ} {X B : Type} (e : Fin k × Fin l ↪ Fin n) (a : X)

def positions (s : Finset (Fin k)) : Finset (Fin n) := (s ×ˢ univ).image e

lemma positions_card : (positions e univ).card = k * l := by
  rw [positions, card_image_of_injective _ e.injective]
  simp

lemma position_mem (s : Finset (Fin k)) (j : Fin k) (r : Fin l) :
    e (j, r) ∈ positions e s ↔ j ∈ s := by
  constructor
  · intro h
    obtain ⟨p, hp, he⟩ := mem_image.mp h
    have hpr := e.injective he
    subst p
    exact (mem_product.mp hp).1
  · exact fun h => mem_image_of_mem _ (mem_product.mpr ⟨h, mem_univ r⟩)

def allWin (s : Finset (Fin k)) (x : Fin n → X) : ℝ :=
  ∏ j ∈ s, if wins e a x j then 1 else 0

def selector (s : Finset (Fin k)) (i : Fin n) (z : X) : ℝ :=
  if i ∈ positions e s then (if z = a then 1 else 0) else 1

lemma allWin_product (s : Finset (Fin k)) (x : Fin n → X) :
    allWin e a s x = ∏ i, selector e a s i (x i) := by
  unfold allWin selector
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_boole, prod_boole]
  have he : (∀ j ∈ s, wins e a x j) ↔ ∀ i ∈ positions e s, x i = a := by
    constructor
    · intro h i hi
      obtain ⟨⟨j, r⟩, hj, rfl⟩ := mem_image.mp hi
      exact h j (mem_product.mp hj).1 r
    · exact fun h j hj r => h _ ((position_mem e s j r).mpr hj)
  by_cases hw : ∀ j ∈ s, wins e a x j
  · rw [ite_eq_left hw, ite_eq_left (he.mp hw)]
  · rw [ite_eq_right hw, ite_eq_right (mt he.mpr hw)]

def lose (x : Fin n → X) : ℝ := if ∃ j, wins e a x j then 0 else 1

lemma lose_expansion (x : Fin n → X) :
    lose e a x = ∑ s : Finset (Fin k), (-1 : ℝ) ^ s.card * allWin e a s x := by
  let g (j : Fin k) : ℝ := if wins e a x j then 1 else 0
  have h : lose e a x = ∏ j, (-g j + 1) := by
    by_cases hw : ∃ j, wins e a x j
    · rw [lose, ite_eq_left hw]
      obtain ⟨j, hj⟩ := hw
      exact (prod_eq_zero (mem_univ j) (by simp [g, hj])).symm
    · rw [lose, ite_eq_right hw]
      exact (prod_eq_one fun j _ => by simp [g, show ¬wins e a x j from fun hj => hw ⟨j, hj⟩]).symm
  rw [h, Fintype.prod_add (fun j => -g j) (fun _ => 1)]
  simp only [prod_neg, prod_const_one, mul_one, g, allWin]

variable [Fintype X] (t : X → ℝ) (ht : Function.Injective t) (hm : 2 ≤ Fintype.card X)

/-- Degree `m - 1` on precisely the occupied positions, zero at every dummy. -/
def peak : Exponent (fun _ : Fin n => X) := fun i =>
  ⟨if i ∈ positions e univ then Fintype.card X - 1 else 0, by
    change (if i ∈ positions e univ then Fintype.card X - 1 else 0) < Fintype.card X
    split_ifs <;> omega⟩

lemma peak_degree : ∑ i, (peak e hm i).val = k * l * (Fintype.card X - 1) := by
  simp only [peak, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, smul_eq_mul,
    positions_card]

lemma allWin_coeff (s : Finset (Fin k)) :
    coeff (fun _ => t) (allWin e a s) (peak e hm) =
      ∏ i, ∑ z, selector e a s i z * dual t (peak e hm i).val z := by
  rw [coeff, Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [allWin_product, prod_mul_distrib]

include ht in
lemma proper_coeff_zero (hl : 0 < l) (s : Finset (Fin k)) (hs : s ≠ univ) :
    coeff (fun _ => t) (allWin e a s) (peak e hm) = 0 := by
  obtain ⟨j, hj⟩ := not_forall.mp (show ¬∀ j, j ∈ s from fun h => hs (eq_univ_of_forall h))
  let i := e (j, ⟨0, hl⟩)
  have h₁ : i ∈ positions e univ := (position_mem e _ _ _).mpr (mem_univ _)
  have h₂ : i ∉ positions e s := mt (position_mem e _ _ _).mp hj
  rw [allWin_coeff]
  apply prod_eq_zero (mem_univ i)
  have hne : (peak e hm i).val ≠ 0 := by
    simp only [peak, ite_eq_left h₁]
    omega
  simp only [selector, ite_eq_right h₂, one_mul, sum_dual t ht, ite_eq_right hne]

include ht in
lemma full_coeff_ne_zero : coeff (fun _ => t) (allWin e a univ) (peak e hm) ≠ 0 := by
  rw [allWin_coeff, prod_ne_zero_iff]
  intro i _
  by_cases hi : i ∈ positions e univ
  · simpa [selector, hi, peak] using dual_top_ne_zero t ht a
  · simp only [selector, ite_eq_right hi, one_mul, sum_dual t ht]
    simp [peak, hi]

include ht in
lemma lose_coeff_ne_zero (hl : 0 < l) : coeff (fun _ => t) (lose e a) (peak e hm) ≠ 0 := by
  have he : coeff (fun _ => t) (lose e a) (peak e hm) =
      ∑ s : Finset (Fin k), (-1 : ℝ) ^ s.card * coeff (fun _ => t) (allWin e a s) (peak e hm) := by
    simp only [coeff, lose_expansion, sum_mul, mul_sum, mul_assoc]
    rw [sum_comm]
  rw [he, sum_eq_single_of_mem univ (mem_univ _) (fun s _ hs => by
    rw [proper_coeff_zero e a t ht hm hl s hs, mul_zero])]
  exact mul_ne_zero (by simp) (full_coeff_ne_zero e a t ht hm)

include ht in
/-- Inclusion-exclusion: only the full set of blocks can contribute to the
coefficient of the peak monomial. This also handles arbitrary dummy positions. -/
theorem tribes_coeff (hk : 0 < k) (hl : 0 < l) (b₀ b₁ : B) (r : B → ℝ) (hb : r b₀ ≠ r b₁) :
    coeff (fun _ => t) (r ∘ tribes e a b₀ b₁) (peak e hm) ≠ 0 := by
  have hx (x : Fin n → X) : (r ∘ tribes e a b₀ b₁) x =
      r b₁ * allWin e a ∅ x + (r b₀ - r b₁) * lose e a x := by
    unfold Function.comp tribes lose allWin
    split <;> simp
  have he : coeff (fun _ => t) (r ∘ tribes e a b₀ b₁) (peak e hm) =
      r b₁ * coeff (fun _ => t) (allWin e a ∅) (peak e hm) +
      (r b₀ - r b₁) * coeff (fun _ => t) (lose e a) (peak e hm) := by
    simp only [coeff, hx, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  have hs : (∅ : Finset (Fin k)) ≠ univ := by
    intro h
    have hh := mem_univ (⟨0, hk⟩ : Fin k)
    rw [← h] at hh
    exact notMem_empty _ hh
  rw [he, proper_coeff_zero e a t ht hm hl ∅ hs, mul_zero, zero_add]
  exact mul_ne_zero (sub_ne_zero.mpr hb) (lose_coeff_ne_zero e a t ht hm hl)

include ht hm in
theorem tribes_degree_lower (hk : 0 < k) (hl : 0 < l) (b₀ b₁ : B) (r : B → ℝ)
    (hb : r b₀ ≠ r b₁) : k * l * (Fintype.card X - 1) ≤
      degree (fun _ => t) (r ∘ tribes e a b₀ b₁) := by
  rw [← peak_degree e hm]
  exact le_sup (f := fun μ : Exponent (fun _ : Fin n => X) => ∑ i, (μ i).val)
    (mem_filter.mpr ⟨mem_univ _, tribes_coeff e a t ht hm hk hl b₀ b₁ r hb⟩)

end MarySensitivity
