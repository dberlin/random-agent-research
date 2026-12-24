module
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Order.Interval.Finset.Fin

@[expose] public section
namespace PartialComposition.Weighted
open Finset

variable {l p : ℕ} (v : Fin l → ℝ)

/-- On each layer this is the product vector; its squared norm is `e_k(v²)`. -/
noncomputable def layerProduct (A : Finset (Fin l)) : ℝ := ∏ i ∈ A, v i

/-- Weighted upward incidence, evaluated by deleting one coordinate at a time. -/
noncomputable def upIncidence (x : Finset (Fin l) → ℝ) (S : Finset (Fin l)) : ℝ :=
  ∑ i ∈ S, v i * x (S.erase i)

theorem upIncidence_layerProduct (S : Finset (Fin l)) :
    upIncidence v (layerProduct v) S = (S.card : ℝ) * layerProduct v S := by
  unfold upIncidence layerProduct
  rw [sum_congr rfl (g := fun _ => ∏ i ∈ S, v i) (fun _ hi => mul_prod_erase S v hi),
    sum_const, nsmul_eq_mul]

/-- Count a marked `p`-set either by the full set or by the set after erasure. -/
theorem weighted_elementary_count (hp : 1 ≤ p) :
    (p : ℝ) * (∑ S ∈ powersetCard p univ, layerProduct v S ^ 2) =
      ∑ A ∈ powersetCard (p - 1) univ, (∑ i ∈ univ \ A, v i ^ 2) * layerProduct v A ^ 2 := by
  calc
    _ = ∑ S ∈ powersetCard p univ, ∑ _i ∈ S, layerProduct v S ^ 2 := by
      rw [mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [sum_const, nsmul_eq_mul, mem_powersetCard_univ.mp hS]
    _ = ∑ A ∈ powersetCard (p - 1) univ, ∑ i ∈ univ \ A, v i ^ 2 * layerProduct v A ^ 2 := by
      rw [sum_sigma', sum_sigma']
      refine sum_nbij' (fun z => ⟨z.1.erase z.2, z.2⟩) (fun z => ⟨insert z.2 z.1, z.2⟩)
        ?_ ?_ ?_ ?_ ?_
      · rintro ⟨S, i⟩ h
        obtain ⟨hS, hi⟩ := mem_sigma.mp h
        exact mem_sigma.mpr ⟨mem_powersetCard_univ.mpr
          ((card_erase_of_mem hi).trans (congrArg (· - 1) (mem_powersetCard_univ.mp hS))),
          mem_sdiff.mpr ⟨mem_univ _, notMem_erase _ _⟩⟩
      · rintro ⟨A, i⟩ h
        obtain ⟨hA, hi⟩ := mem_sigma.mp h
        refine mem_sigma.mpr ⟨mem_powersetCard_univ.mpr ?_, mem_insert_self _ _⟩
        rw [card_insert_of_notMem (mem_sdiff.mp hi).2, mem_powersetCard_univ.mp hA,
          Nat.sub_add_cancel hp]
      · rintro ⟨S, i⟩ h
        exact congrArg (fun T => Sigma.mk T i) (insert_erase (mem_sigma.mp h).2)
      · rintro ⟨A, i⟩ h
        exact congrArg (fun T => Sigma.mk T i) (erase_insert (mem_sdiff.mp (mem_sigma.mp h).2).2)
      · rintro ⟨S, i⟩ h
        exact (congrArg (· ^ 2) (mul_prod_erase S v (mem_sigma.mp h).2)).symm.trans
          (mul_pow _ _ _)
    _ = _ := by simp_rw [sum_mul]

/-- Removing any `p-1` coordinates leaves at least the squared weight of the
tail beginning at the `p`-th coordinate (index `p-1` in `Fin l`). -/
theorem sorted_tail_le_remaining (hv : Antitone v) (hpos : ∀ i, 0 < v i)
    (hp : 1 ≤ p) (hl : p ≤ l) {A : Finset (Fin l)} (hA : A.card = p - 1) :
    (∑ i : Fin l with p - 1 ≤ i.val, v i ^ 2) ≤ ∑ i ∈ univ \ A, v i ^ 2 := by
  let j : Fin l := ⟨p - 1, by omega⟩
  let H := Iio j
  have ht : univ.filter (fun i : Fin l => p - 1 ≤ i.val) = univ \ H := by
    ext i
    simp [H, Fin.lt_def, j]
  rw [ht, sum_sdiff_eq_sub (subset_univ H), sum_sdiff_eq_sub (subset_univ A)]
  apply sub_le_sub_left
  rw [← sum_inter_add_sum_sdiff A H, ← sum_inter_add_sum_sdiff H A, inter_comm A H]
  apply add_le_add_right
  have hcard : (A \ H).card = (H \ A).card :=
    card_sdiff_eq_card_sdiff_iff.mpr (hA.trans (Fin.card_Iio j).symm)
  calc
    _ ≤ (A \ H).card • (v j ^ 2) := by
      apply sum_le_card_nsmul
      intro i hi
      exact (sq_le_sq₀ (hpos i).le (hpos j).le).mpr
        (hv (le_of_not_gt fun hij => (mem_sdiff.mp hi).2 (mem_Iio.mpr hij)))
    _ = (H \ A).card • (v j ^ 2) := by rw [hcard]
    _ ≤ _ := by
      apply card_nsmul_le_sum
      intro i hi
      exact (sq_le_sq₀ (hpos j).le (hpos i).le).mpr (hv (mem_Iio.mp (mem_sdiff.mp hi).1).le)

/-- The product vector is nonzero on the lower layer and witnesses the squared
incidence norm lower bound `p * ∑_{j ≥ p} vⱼ²` with one-based indexing. -/
theorem tail_incidence_witness (hv : Antitone v) (hpos : ∀ i, 0 < v i)
    (hp : 1 ≤ p) (hl : p ≤ l) :
    0 < (∑ A ∈ powersetCard (p - 1) univ, layerProduct v A ^ 2) ∧
    (p : ℝ) * (∑ i : Fin l with p - 1 ≤ i.val, v i ^ 2) *
        (∑ A ∈ powersetCard (p - 1) univ, layerProduct v A ^ 2) ≤
      ∑ S ∈ powersetCard p univ, upIncidence v (layerProduct v) S ^ 2 := by
  constructor
  · refine sum_pos (fun A _ => pow_pos (prod_pos fun i _ => hpos i) 2) ?_
    rw [powersetCard_nonempty, card_univ, Fintype.card_fin]
    omega
  · rw [mul_assoc]
    calc
      _ ≤ (p : ℝ) * (∑ A ∈ powersetCard (p - 1) univ,
          (∑ i ∈ univ \ A, v i ^ 2) * layerProduct v A ^ 2) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [mul_sum]
        refine sum_le_sum fun A hA => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        exact sorted_tail_le_remaining v hv hpos hp hl (mem_powersetCard_univ.mp hA)
      _ = _ := by
        rw [← weighted_elementary_count v hp, ← mul_assoc, ← sq, mul_sum]
        refine sum_congr rfl fun S hS => ?_
        rw [upIncidence_layerProduct, mem_powersetCard_univ.mp hS, mul_pow]

#check upIncidence_layerProduct
#check weighted_elementary_count
#check sorted_tail_le_remaining
#check tail_incidence_witness
#print axioms upIncidence_layerProduct
#print axioms weighted_elementary_count
#print axioms sorted_tail_le_remaining
#print axioms tail_incidence_witness
end PartialComposition.Weighted
