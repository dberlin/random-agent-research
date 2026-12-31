module

public import PachBodySupport
public import PachUpperBallProduct

@[expose] public section
noncomputable section
namespace PachSelection.BodyCone
open MeasureTheory Matrix Finset Real
variable {k : ℕ}
local notation "ι" => Fin (k+1)
local notation "E" => EuclideanSpace ℝ (Fin k)

/-- Combine the row estimates at their actual contact points. The
directed tree inequality supplies the homogeneous determinant of the
inscribed simplex, without replacing it by a ball determinant bound. -/
lemma contact_product (B : Set E) (x : ι → E) (p : E) (t : Matrix ι ι ℝ)
    (ht : ∀ i j, i ≠ j → 0 < t i j)
    (hrow : ∀ i, volume.real (B ∩ ballCone x i p) ≤
      |(ballAugment x).det| * ((k:ℝ)^k/k.factorial) * ∏ j ∈ univ.erase i, t i j) :
    ∏ i, volume.real (B ∩ ballCone x i p) ≤
      (((k:ℝ)/(k+1))^k * volume.real (convexHull ℝ
        (Set.range (fun i => p + ∑ j, t i j • (x j-x i)))))^(k+1) := by
  have hv := prod_le_prod₀ (s := univ) (fun _ _ => measureReal_nonneg) (fun i _ => hrow i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hv
  have htree := tree_det_bound t (by simp) ht
  simp only [Fintype.card_fin,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at htree
  let c := ((k:ℝ)/(k+1))^k / k.factorial
  let D := |(ballAugment x).det|
  have hscale : D * ((k:ℝ)^k/k.factorial) = c * D * ((k:ℝ)+1)^k := by
    unfold c
    rw [div_pow]
    field_simp
  have hc : 0 ≤ c*D := by unfold c D; positivity
  refine hv.trans ?_
  rw [hscale,mul_pow,mul_assoc,hull_volume,ballAugment_tree_abs_det]
  refine (mul_le_mul_of_nonneg_left htree (pow_nonneg hc _)).trans_eq ?_
  rw [← mul_pow]
  change (c*D*|(treeMatrix t).det|)^(k+1) = _
  unfold c D
  congr 1
  ring

/-- An actual tuple in `B` suffices, including when some intersection
has zero volume. Neither `p ∈ B` nor positive volume of `B` is required. -/
theorem inscribed_bound {B : Set E} (hb : IsCompact B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (x : ι → E) (hx : AffineIndependent ℝ x) (p : E) :
    ∃ z : ι → E, (∀ i, z i ∈ B) ∧
      (∏ i, volume.real (B ∩ ballCone x i p)) ^ (1 / (↑(k+1 : ℕ):ℝ)) ≤
        ((k:ℝ)/(k+1))^k * volume.real (convexHull ℝ (Set.range z)) := by
  by_cases h : ∀ i, 0 < volume.real (B ∩ ballCone x i p)
  · choose t ht hz hr using fun i => support_row B x i p hb hc (augmented_ne x hx) (h i)
    let z (i : ι) := p+∑ j, t i j • (x j-x i)
    refine ⟨z,hz,?_⟩
    have hs := contact_product B x p (Matrix.of t) ht hr
    have hp : 0 ≤ ((k:ℝ)/(k+1))^k * volume.real (convexHull ℝ (Set.range z)) :=
      mul_nonneg (by positivity) measureReal_nonneg
    rw [one_div]
    exact (rpow_le_rpow (prod_nonneg (fun i _ => (h i).le)) hs (by positivity)).trans_eq
      (pow_rpow_inv_natCast hp (Nat.succ_ne_zero k))
  · push Not at h
    obtain ⟨i,hi⟩ := h
    obtain ⟨a,ha⟩ := hn
    refine ⟨fun _ => a,fun _ => ha,?_⟩
    rw [prod_eq_zero (mem_univ i) (le_antisymm hi measureReal_nonneg),Real.zero_rpow (by positivity)]
    exact mul_nonneg (by positivity) measureReal_nonneg

end PachSelection.BodyCone
