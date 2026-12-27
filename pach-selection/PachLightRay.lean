module

public import PachLightTail

/-! The minimum principle for centered cells. Only the lower bound on row sums is needed. -/

@[expose] public section
namespace PachSelection
open Matrix Finset

variable {d : ℕ} {S Y : Matrix (Fin d) (Fin d) ℝ} {a b c : ℝ}

private theorem light_minimum (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : d*c < 1) (hgap : d*b + b + 2*d*c*((1+d*a)/(1-d*c)) < 1)
    (hs : ∀ i j, |S i j| ≤ a) (hss : ∀ i j, |(S*S) i j| ≤ c)
    (hy : ∀ i, lightBox i a b (Y i)) (hys : ∀ i j, |(Y*S) i j| ≤ c)
    {x : Fin d → ℝ} (hx : x ≠ 0) (hpos : ∀ i, 0 ≤ ((1+S+Y) *ᵥ x) i) :
    0 < ∑ j, ((1+S) *ᵥ x) j := by
  let m := (1+S) *ᵥ x
  let R := (1+d*a)/(1-d*c)
  have hR : 0 ≤ R := div_nonneg (by positivity) (sub_pos.mpr hsmall).le
  have hm : ∑ j, |x j| ≤ R * ∑ j, |m j| := by
    simpa only [Fintype.card_fin] using shift_l1_bound hs hss (by simpa using hsmall) x
  have hx1 : 0 < ∑ j, |x j| := by
    obtain ⟨j,hj⟩ := Function.ne_iff.mp hx
    exact sum_pos' (fun _ _ => abs_nonneg _) ⟨j,mem_univ _,abs_pos.mpr hj⟩
  change 0 < ∑ j, m j
  by_contra! hsum
  let : NeZero d := ⟨hd.ne'⟩
  obtain ⟨i,_,hmin⟩ := exists_min_image univ m univ_nonempty
  have hmi : m i < 0 := by
    by_contra! h
    have habs : ∑ j, |m j| = ∑ j, m j :=
      sum_congr rfl fun j hj => abs_of_nonneg (h.trans (hmin j hj))
    rw [habs] at hm
    exact (hx1.trans_le hm).not_ge (mul_nonpos_of_nonneg_of_nonpos hR hsum)
  have hmabs : ∑ j, |m j| ≤ -(2*d*m i) := by
    have h : ∑ j, |m j| ≤ ∑ j, (m j - 2*m i) :=
      sum_le_sum fun j hj => abs_le.mpr (by constructor <;> linarith only [hmin j hj, hmi])
    rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    linarith only [h, hsum]
  have hYm : (Y *ᵥ m) i ≤ -((d*b+b)*m i) := by
    have h : ∑ j, Y i j * m j ≤ ∑ j, (b*(m j-m i) + Y i j * m i) := by
      refine sum_le_sum fun j hj => ?_
      linarith only [mul_le_mul_of_nonneg_right ((hy i).2.1 j).2 (sub_nonneg.mpr (hmin j hj))]
    rw [sum_add_distrib, ← mul_sum, ← sum_mul, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h
    change ∑ j, Y i j * m j ≤ _
    linarith only [h, mul_le_mul_of_nonpos_right (hy i).2.2 hmi.le,
      mul_nonpos_of_nonneg_of_nonpos hb hsum]
  have herr : - (c * ∑ j, |x j|) ≤ ((Y*S) *ᵥ x) i := by
    apply (abs_le.mp (show |∑ j, (Y*S) i j * x j| ≤ c * ∑ j, |x j| from ?_)).1
    rw [mul_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hys i j) (abs_nonneg _)
  have he : (Y *ᵥ m) i = (Y *ᵥ x) i + ((Y*S) *ᵥ x) i := by
    simp only [m, add_mulVec, one_mulVec, mulVec_add, mulVec_mulVec, Pi.add_apply]
  have hi : 0 ≤ m i + (Y *ᵥ x) i := by simpa only [m, add_mulVec, Pi.add_apply] using hpos i
  change d*b + b + 2*d*c*R < 1 at hgap
  linarith only [hi, hYm, he, herr, mul_lt_mul_of_neg_right hgap hmi,
    mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hmabs hR)) hc]

/-- All matrices with rows in the trimmed cells have the same strictly positive ray. -/
theorem light_positive_ray (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsmall : d*c < 1) (hgap : d*b + b + 2*d*c*((1+d*a)/(1-d*c)) < 1)
    (hs : ∀ i j, |S i j| ≤ a) (hss : ∀ i j, |(S*S) i j| ≤ c)
    (hy : ∀ i, lightBox i a b (Y i)) (hys : ∀ i j, |(Y*S) i j| ≤ c) :
    ∃ w : Fin d → ℝ, (∀ i, 0 < w i) ∧ w ᵥ* (1+S+Y) = 1 ᵥ* (1+S) := by
  let M := 1 + S + Y
  have hpos := @light_minimum d S Y a b c hd ha hb hc hsmall hgap hs hss hy hys
  have hu : IsUnit M := by
    apply mulVec_injective_iff_isUnit.mp
    change Function.Injective M.mulVecLin
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change M *ᵥ x = 0 at hx
    by_contra hn
    have h1 := hpos hn (fun i => le_of_eq (congrFun hx i).symm)
    have h2 := hpos (neg_ne_zero.mpr hn) (by
      change ∀ j, 0 ≤ (M *ᵥ (-x)) j
      rw [mulVec_neg, hx, neg_zero]; exact fun _ => le_rfl)
    rw [mulVec_neg] at h2
    simp only [Pi.neg_apply, sum_neg_distrib] at h2
    linarith only [h1,h2]
  obtain ⟨w,hw⟩ := vecMul_surjective_iff_isUnit.mpr hu (1 ᵥ* (1+S))
  change w ᵥ* M = 1 ᵥ* (1+S) at hw
  refine ⟨w, fun i => ?_, hw⟩
  obtain ⟨x,hx⟩ := mulVec_surjective_iff_isUnit.mpr hu (Pi.single i 1)
  change M *ᵥ x = Pi.single i 1 at hx
  have hn : x ≠ 0 := by rintro rfl; simpa using congrFun hx i
  have h := hpos hn (by
    change ∀ j, 0 ≤ (M *ᵥ x) j
    rw [hx]; intro j; simp [Pi.single_apply]; split <;> norm_num)
  have he : w i = ∑ j, ((1+S) *ᵥ x) j := by
    calc
      w i = w ⬝ᵥ (Pi.single i 1) := by simp
      _ = w ⬝ᵥ (M *ᵥ x) := by rw [hx]
      _ = (w ᵥ* M) ⬝ᵥ x := by rw [dotProduct_mulVec]
      _ = (1 : Fin d → ℝ) ⬝ᵥ ((1+S) *ᵥ x) := by rw [hw, dotProduct_mulVec]
      _ = _ := by simp [dotProduct]
  exact h.trans_eq he.symm

end PachSelection
