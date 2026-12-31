module

public import PachSmallMass
public import PachSmallFactor
public import PachFourEdges

@[expose] public section
noncomputable section
namespace PachSelection.FacetWeights
open Finset Orthant Real
variable {n : ℕ} (F : FacetWeights n)
local notation "ι" => Fin (n+2)
variable {I : Finset (Fin (n+2))} {i j k l : Fin (n+2)} {t : ℝ}

def ramp (t : ℝ) (i j : ι) := s n + t * F.H i j

lemma ramp_eq (t : ℝ) (h : i ≠ j) :
    segment (regular n) F.covariance t i j = -F.ramp t i j := by
  simp only [Orthant.segment,regular,covariance,H,ramp,ite_eq_right h]
  ring

lemma ramp_le (hm : F.M ≤ 0.051) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : i ≠ j) :
    F.ramp t i j ≤ 0.051 := by
  have hx := (edge_le F.x h).trans hm
  rw [ramp,H,ite_eq_right h]
  linarith only [mul_le_mul_of_nonneg_left hx ht.1,mul_le_mul_of_nonneg_left (F.s_le.trans hm)
    (sub_nonneg.mpr ht.2)]

lemma ramp_down (ht : t ∈ Set.Icc (0:ℝ) 1) (i j : ι) :
    down (F.ramp t i j) ≤ t * down (F.H i j) := by
  have hs : 0 ≤ s n := by unfold s; positivity
  exact max_le (mul_nonneg ht.1 (down_nonneg _)) (by
    unfold ramp
    linarith only [hs,mul_le_mul_of_nonneg_left (down_ge (F.H i j)) ht.1])

lemma ramp_bounds (hm : F.M ≤ 0.051) (ht : t ∈ Set.Icc (0:ℝ) 1) (h : i ≠ j)
    (hn : down (F.H i j) ≤ 0.237) :
    |F.ramp t i j| ≤ 0.237 ∧ (F.ramp t i j)^2 ≤ 0.051^2 + (0.237*t)^2 := by
  have hx := F.ramp_le hm ht h
  have hd : down (F.ramp t i j) ≤ 0.237*t := by
    rw [mul_comm]
    exact (F.ramp_down ht _ _).trans (mul_le_mul_of_nonneg_left hn ht.1)
  refine ⟨abs_le.mpr ⟨?_,by linarith⟩, (down_sq hx).trans (add_le_add_right
    (pow_le_pow_left₀ (down_nonneg _) hd 2) _)⟩
  linarith only [hd,down_ge (F.ramp t i j),ht.2]

theorem small_edge (hP : Plackett ι) (hm : F.M ≤ 0.051) (hc : I.card = 4)
    (hn : F.B I-F.S I ≤ 0.237) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hp : Positive I (segment (regular n) F.covariance t))
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (hl : l ∈ I)
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (hkl : k ≠ l) :
    smallCharge t (F.H i j) (F.ramp t k l) ≤
      F.H i j * factor I (segment (regular n) F.covariance t) i j := by
  have hdg (p : ι) : Orthant.segment (regular n) F.covariance t p p = 1 := by
    simp [Orthant.segment,regular,covariance]
  obtain ⟨h₁,h₂⟩ := F.signed_four hc hi hj hk hl hij hik hil hjk hjl hkl
  have hmass : down (F.H i j) + (down (F.H k i)+down (F.H k j)+down (F.H l i)+down (F.H l j)) +
      down (F.H k l) ≤ 0.237 := by
    simp only [down_eq,F.H_symm k i,F.H_symm k j,F.H_symm l i,F.H_symm l j]
    linarith only [h₁,h₂,hn]
  have hb := down_nonneg (F.H i j)
  have hd := down_nonneg (F.H k l)
  have he : 0 ≤ down (F.H k i)+down (F.H k j)+down (F.H l i)+down (F.H l j) :=
    add_nonneg (add_nonneg (add_nonneg (down_nonneg _) (down_nonneg _)) (down_nonneg _)) (down_nonneg _)
  obtain ⟨hr,hr'⟩ := F.ramp_bounds hm ht hij (by linarith only [hmass,hd,he])
  have hkl' := (F.ramp_bounds hm ht hkl (by linarith only [hmass,hb,he])).1
  have hsum : down (F.ramp t k i)+down (F.ramp t k j)+down (F.ramp t l i)+down (F.ramp t l j) ≤
      0.237*t := by
    have h : down (F.H k i)+down (F.H k j)+down (F.H l i)+down (F.H l j) ≤ 0.237 := by
      linarith only [hmass,hb,hd]
    linarith only [mul_le_mul_of_nonneg_left h ht.1,F.ramp_down ht k i,F.ramp_down ht k j,
      F.ramp_down ht l i,F.ramp_down ht l j]
  have hz := small_opposite hdg (F.ramp_eq t hij) (F.ramp_eq t hik.symm) (F.ramp_eq t hjk.symm)
    (F.ramp_eq t hil.symm) (F.ramp_eq t hjl.symm) (F.ramp_eq t hkl) ht hr hkl'
    (F.ramp_le hm ht hik.symm) (F.ramp_le hm ht hjk.symm) (F.ramp_le hm ht hil.symm)
    (F.ramp_le hm ht hjl.symm) hsum
  rw [four_pair_factor hP hp hi hj hk hl hc hij hik hil hjk hjl hkl,pairDet,hdg,hdg,
    F.ramp_eq t hij,one_mul,neg_sq]
  exact small_linear ht hr hr' hkl' hz _

end PachSelection.FacetWeights
