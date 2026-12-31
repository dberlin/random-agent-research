module

public import PlackettPublic
public import PachLocalFactor
public import PachRegularFrame

@[expose] public section
namespace PachSelection.Spherical
open Finset Orthant Real
variable {n : ℕ} {R S : Simplex n} {r s : ℝ}

/-- Every orthant involving at least two of the regular normals is
    strictly increasing in the common off-diagonal correlation. -/
theorem regular_chance_strict (hR : R.Regular r) (hS : S.Regular s) (lt : r < s)
    {I : Finset (Fin n)} (size : 2 ≤ I.card) : chance I R.normals < chance I S.normals := by
  have ha := gram_positive I R.independent
  have hb := gram_positive I S.independent
  have hd (i) (_ : i ∈ I) : gram R.normals i i = gram S.normals i i :=
    (R.unit i).trans (S.unit i).symm
  obtain ⟨t,ht,eq⟩ := plackett_mvt (plackett _) ha hb hd
  let C := segment (gram R.normals) (gram S.normals) t
  let a := fun i j => (gram S.normals i j - gram R.normals i j) * Orthant.factor I C i j
  have pos : Positive I C := positive_segment_closed ha hb (Set.Ioo_subset_Icc_self ht)
  have nn (i j) : 0 ≤ a i j := by
    refine mul_nonneg (sub_nonneg.mpr ?_) (factor_nonneg _ _ _ _)
    rw [hR i j,hS i j]
    split
    · exact le_rfl
    · exact lt.le
  obtain ⟨i,hi,j,hj,ne⟩ := one_lt_card.mp size
  have entry : 0 < a i j := by
    refine mul_pos (sub_pos.mpr ?_) (factor_pos pos hi hj)
    rw [hR i j,hS i j,ite_eq_right ne,ite_eq_right ne]
    exact lt
  have h : 0 < edgeSum I (gram R.normals) (gram S.normals) C :=
    (entry.trans_le (single_le_sum (f := a i) (fun k _ => nn i k) hj)).trans_le
      (single_le_sum (f := fun k => ∑ l ∈ I, a k l) (fun k _ => sum_nonneg fun l _ => nn k l) hi)
  have ratio_lt := sub_pos.mp (pos_of_mul_pos_right (h.trans_eq eq.symm) pi_pos.le)
  rw [independent_chance I R.independent,independent_chance I S.independent]
  exact lt_of_mul_lt_mul_left ratio_lt (by positivity : 0 ≤ (2:ℝ)^I.card)

theorem regular_volume_strict (hn : 2 ≤ n) (hR : R.Regular r) (hS : S.Regular s) (lt : r < s) :
    R.volume < S.volume :=
  regular_chance_strict hR hS lt (I := univ) (by simpa using hn)

theorem regular_vertex_strict (hn : 3 ≤ n) (hR : R.Regular r) (hS : S.Regular s) (lt : r < s)
    (i : Fin n) : R.angle i < S.angle i :=
  regular_chance_strict hR hS lt (I := univ.erase i) (by
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    omega)

lemma zero_volume (hR : R.Regular 0) : R.volume = 1 / (2:ℝ)^n := by
  have e : Orthant.diag (gram R.normals) = gram R.normals := by
    funext i j
    rw [Orthant.diag,R.unit,hR i j]
  have h := ratio_diag univ (gram R.normals) (fun i _ => by rw [R.unit]; exact zero_lt_one)
  rw [e,ratio,card_univ,Fintype.card_fin] at h
  rw [R.volume_eq,eq_div_iff (by positivity),mul_comm]
  exact h

/-- Nonnegative correlation is precisely the volume range beginning at
    the independent orthant, including its lower endpoint. -/
theorem regular_volume_threshold (hn : 2 ≤ n) (hR : R.Regular r) :
    1 / (2:ℝ)^n ≤ R.volume ↔ 0 ≤ r := by
  obtain ⟨S,hS⟩ := exists_regular (by omega : 0 < n) (by norm_num : (0:ℝ) < 1) (by simp)
  rw [← zero_volume hS]
  constructor
  · exact fun h => le_of_not_gt fun neg => (regular_volume_strict hn hR hS neg).not_ge h
  · intro h
    rcases h.eq_or_lt with e|lt
    · subst r
      exact ((zero_volume hS).trans (zero_volume hR).symm).le
    exact (regular_volume_strict hn hS hR lt).le

end PachSelection.Spherical
