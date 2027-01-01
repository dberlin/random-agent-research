module

public import PlackettSimplex

@[expose] public section
noncomputable section
namespace PachSelection.Orthant
open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι}

/-- In the equicorrelated array the negative conditional correlation is at
least the negative marginal correlation. Only the inequality is needed. -/
lemma equicorrelated_opposite {u : ℝ} (hu : 0 ≤ u) (hp : Positive I A)
    (hd : ∀ i ∈ I, A i i = 1) (he : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j = -u)
    {i j k l : ι} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≠ j)
    (hk : k ∈ rest I i j) (hl : l ∈ rest I i j) (hkl : k ≠ l) :
    u ≤ opposite A i j k l := by
  have h := conditional_positive hp hi hj hij
  have hc (p : ι) (hp' : p ∈ rest I i j) (q : ι) (hq : q ∈ rest I i j) :
      conditional A i j p q ≤ A p q := by
    obtain ⟨hpj,hpi,hpI⟩ := mem_erase.mp hp' |>.imp_right mem_erase.mp
    obtain ⟨hqj,hqi,hqI⟩ := mem_erase.mp hq |>.imp_right mem_erase.mp
    unfold conditional correction
    apply sub_le_self
    apply div_nonneg _ (positive_pair_det hp hi hj hij).le
    rw [hd i hi,hd j hj,he i hi j hj hij,he p hpI i hi hpi,he p hpI j hj hpj,
      he q hqI i hi hqi,he q hqI j hj hqj]
    linarith only [sq_nonneg u,pow_nonneg hu 3]
  have hvar (p : ι) (hp' : p ∈ rest I i j) : conditional A i j p p ≤ 1 :=
    (hc p hp' p hp').trans_eq (hd p (rest_subset _ _ _ hp'))
  have ht := mul_pos (positive_diag_entry h hk) (positive_diag_entry h hl)
  have hs : √(conditional A i j k k * conditional A i j l l) ≤ 1 := by
    rw [Real.sqrt_le_iff]
    exact ⟨zero_le_one,(mul_le_mul (hvar k hk) (hvar l hl) (positive_diag_entry h hl).le
      zero_le_one).trans_eq (by norm_num)⟩
  have ho := hc k hk l hl
  rw [he k (rest_subset _ _ _ hk) l (rest_subset _ _ _ hl) hkl] at ho
  rw [opposite,← neg_div,le_div_iff₀ (Real.sqrt_pos.mpr ht)]
  linarith only [ho,mul_le_mul_of_nonneg_left hs hu]

lemma regular_factor_bound {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.04)
    (hp : Positive I A) (hc : I.card = 4) (hd : ∀ i ∈ I, A i i = 1)
    (he : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → A i j = -u) {i j : ι} (hi : i ∈ I)
    (hj : j ∈ I) (hij : i ≠ j) : factor I A i j ≤ 1 - 8/15*u := by
  obtain ⟨k,l,hkl,hr⟩ := opposite_pair hc hi hj hij
  have ho := equicorrelated_opposite hu hp hd he hi hj hij
    (show k ∈ rest I i j by rw [hr]; simp) (show l ∈ rest I i j by rw [hr]; simp) hkl
  have harc : u ≤ arcsin (opposite A i j k l) := by
    refine le_trans ?_ (arcsin_le_arcsin ho)
    linarith only [arcsin_cubic hu (by linarith),pow_nonneg hu 3]
  have hπ : (0.6:ℝ) ≤ 2/π := by
    rw [le_div_iff₀ pi_pos]
    linarith only [Real.pi_lt_d2]
  have hden : 0 < 1-u^2 := by nlinarith
  have hnum : 1-2/π*arcsin (opposite A i j k l) ≤ 1-0.6*u :=
    sub_le_sub_left (mul_le_mul hπ harc hu (by positivity)) _
  have hroot : 1-u^2 ≤ √(1-u^2) := by
    apply (Real.le_sqrt hden.le hden.le).mpr
    linarith only [mul_nonneg (sq_nonneg u) hden.le]
  rw [four_factor (plackett ι) hp hi hj hij hr hkl,pairDet,hd i hi,hd j hj,
    he i hi j hj hij,neg_sq,one_mul,div_le_iff₀ (Real.sqrt_pos.mpr hden)]
  refine hnum.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hroot (by linarith : 0 ≤ 1-8/15*u)))
  linarith only [hu,pow_nonneg hu 3,mul_le_mul_of_nonneg_left hu' hu]

end PachSelection.Orthant

namespace PachSelection.FacetWeights
open Finset Real Orthant
variable {n : ℕ}
local notation "ι" => Fin (n+2)

/-- The regular deficit including the quadratic saving, over the entire
parameter range of the 26-facet selector. -/
theorem regular_deficit_26 (hN : 26 ≤ n+2) {I : Finset ι} (hc : I.card = 4) :
    deficit (regularAngle I) ≤ 6*s n - 1.6*(s n)^2 := by
  have hs : 0 < s n := by unfold s; positivity
  have hs' : s n ≤ 0.04 := by
    unfold s
    have h : 25 ≤ (n:ℝ)+1 := by exact_mod_cast (show 25 ≤ n+1 by omega)
    rw [div_le_iff₀ (by positivity)]
    linarith
  let R := regular n
  have hp : Positive I R := by
    have h := regular_cost I
    rw [hc,Nat.cast_ofNat] at h
    exact positive_of_cost (fun i _ j _ => regular_symm i j) (by change cost I (regular n) < 1; linarith)
  have hd : ∀ i ∈ I, 0 < R i i := by simp [R,regular]
  let f (t : ℝ) := -6*s n*t + 3.2*(s n)^2*(t-t^2/2)
  have h : f 1 - f 0 ≤ dropAt I (Orthant.diag R) - dropAt I R := by
    apply dropAt_compare (plackett ι) hp (positive_diagonal hd) (by simp [Orthant.diag])
    intro t ht
    let A := Orthant.segment R (Orthant.diag R) t
    let u := (1-t)*s n
    have hu : 0 ≤ u := mul_nonneg (sub_nonneg.mpr ht.2) hs.le
    have hu' : u ≤ 0.04 := (mul_le_of_le_one_left hs.le (by linarith [ht.1])).trans hs'
    have hA : Positive I A := positive_segment_closed hp (positive_diagonal hd) ht
    have ha (i : ι) (_ : i ∈ I) : A i i = 1 := by
      simp [A,Orthant.segment,Orthant.diag,R,regular]
    have he (i : ι) (_ : i ∈ I) (j : ι) (_ : j ∈ I) (hij : i ≠ j) : A i j = -u := by
      simp [A,Orthant.segment,Orthant.diag,R,regular,hij,u]
    have hsum : edgeSum I R (Orthant.diag R) A ≤ 12*(s n*(1-8/15*u)) := by
      calc
        _ ≤ ∑ _i ∈ I, (3:ℝ)*(s n*(1-8/15*u)) := by
          apply sum_le_sum
          intro i hi
          rw [← sum_erase_add _ _ hi,show Orthant.diag R i i = R i i by simp [Orthant.diag],
            sub_self,zero_mul,add_zero]
          have hcard : (I.erase i).card = 3 := by rw [card_erase_of_mem hi,hc]
          have hconst : (3:ℝ)*(s n*(1-8/15*u)) = ∑ _j ∈ I.erase i, s n*(1-8/15*u) := by
            simp [hcard]
          rw [hconst]
          apply sum_le_sum
          intro j hj
          have hij := (ne_of_mem_erase hj).symm
          rw [show Orthant.diag R i j - R i j = s n by simp [R,regular,Orthant.diag,hij]]
          exact mul_le_mul_of_nonneg_left (regular_factor_bound hu hu' hA hc ha he hi
            (mem_of_mem_erase hj) hij) hs.le
        _ = _ := by rw [sum_const,nsmul_eq_mul,hc,Nat.cast_ofNat]; ring
    have hder := hasDerivAt_id' t
    refine ⟨_,(hder.const_mul (-6*s n)).add
      ((hder.sub ((hder.pow 2).div_const 2)).const_mul (3.2*(s n)^2)),?_⟩
    change _ ≤ -edgeSum I R (Orthant.diag R) A / 2
    unfold u at hsum
    norm_num
    linarith only [hsum]
  rw [show dropAt I (Orthant.diag R) = 0 by rw [dropAt,ratio_diag I R hd]; ring,
    dropAt_eq hc] at h
  unfold f at h
  change deficit (probability I R) ≤ _
  linarith only [h]

end PachSelection.FacetWeights
