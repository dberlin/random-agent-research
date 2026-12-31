module

public import PachBivariate

@[expose] public section
noncomputable section
namespace PachSelection.Orthant

open Finset Real
variable {ι : Type} [DecidableEq ι] {I : Finset ι} {A : ArrayOn ι} {i j : ι}

lemma positive_diag_entry (hp : Positive I A) (hi : i ∈ I) : 0 < A i i := by
  have h := hp.2 (fun k => if k = i then 1 else 0) ⟨i, hi, by simp⟩
  simpa [ite_mul, mul_ite, hi] using h

lemma positive_pair_det (hp : Positive I A) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    0 < pairDet A i j := by
  have hjj := positive_diag_entry hp hj
  let v (k : ι) := (if k = i then A j j else 0) - (if k = j then A i j else 0)
  have h := hp.2 v ⟨i, hi, by simp [v, hne, hjj.ne']⟩
  simp only [v, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
    sum_ite_eq', hi, hj, ite_true, hp.1 j hj i hi] at h
  apply pos_of_mul_pos_right _ hjj.le
  unfold pairDet
  linarith only [h]

/-- The two regression coefficients for each coordinate against the pivot pair. -/
def regress (A : ArrayOn ι) (i j k : ι) :=
  (A j j * A k i - A i j * A k j) / pairDet A i j

omit [DecidableEq ι] in
lemma correction_eq (hs : A i j = A j i) (k l : ι) :
    correction A i j k l = regress A i j k * A l i + regress A j i k * A l j := by
  simp only [regress, correction, pairDet, ← hs, mul_comm (A j j) (A i i),
    div_mul_eq_mul_div, add_div]

omit [DecidableEq ι] in
lemma regress_eq (hs : A i j = A j i) (hd : pairDet A i j ≠ 0) (k : ι) :
    A i i * regress A i j k + A i j * regress A j i k = A k i := by
  have hd' : pairDet A j i = pairDet A i j := by unfold pairDet; rw [hs, mul_comm]
  rw [regress, regress, hd', ← hs, ← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hd]
  unfold pairDet
  ring

omit [DecidableEq ι] in
lemma correction_symm (A : ArrayOn ι) (i j k l : ι) : correction A i j k l = correction A i j l k := by
  unfold correction
  ring

/-- Positivity survives conditioning on any pair inside the principal block. -/
theorem conditional_positive (hp : Positive I A) (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j) :
    Positive (rest I i j) (conditional A i j) := by
  let R := rest I i j
  have hsub : R ⊆ I := rest_subset I i j
  refine ⟨fun k hk l hl => ?_, ?_⟩
  · rw [conditional, conditional, hp.1 k (hsub hk) l (hsub hl), correction_symm]
  intro v hv
  obtain ⟨m, hm, hvm⟩ := hv
  let x := ∑ k ∈ R, v k * regress A i j k
  let y := ∑ k ∈ R, v k * regress A j i k
  let w (k : ι) := if k = i then -x else if k = j then -y else v k
  have hw (k : ι) (hk : k ∈ R) : w k = v k := by
    obtain ⟨hkj,hk'⟩ := mem_erase.mp hk
    have hki := ne_of_mem_erase hk'
    simp [w, hki, hkj]
  have hsum (f : ι → ℝ) : ∑ k ∈ I, f k = (∑ k ∈ R, f k) + f j + f i := by
    rw [← sum_erase_add I f hi, ← sum_erase_add (I.erase i) f (mem_erase.mpr ⟨hne.symm,hj⟩)]
    rfl
  have hxy (k l : ι) (hs : A k l = A l k) (hd : pairDet A k l ≠ 0) :
      A k k * (∑ m ∈ R, v m * regress A k l m) + A k l * (∑ m ∈ R, v m * regress A l k m) =
        ∑ m ∈ R, v m * A m k := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro m _
    linarith only [congrArg (fun a => v m * a) (regress_eq hs hd m)]
  have hs := hp.1 i hi j hj
  have hx : A i i * x + A i j * y = ∑ k ∈ R, v k * A k i :=
    hxy i j hs (positive_pair_det hp hi hj hne).ne'
  have hy : A j j * y + A j i * x = ∑ k ∈ R, v k * A k j :=
    hxy j i hs.symm (positive_pair_det hp hj hi hne.symm).ne'
  have hrow (k : ι) : ∑ l ∈ I, w l * A l k = (∑ l ∈ R, v l * A l k) - y*A j k - x*A i k := by
    have he : (∑ l ∈ R, w l * A l k) = ∑ l ∈ R, v l * A l k :=
      sum_congr rfl fun l hl => by rw [hw l hl]
    rw [hsum, show w j = -y by simp [w, hne.symm], show w i = -x by simp [w], he]
    ring
  have h₁ : (∑ l ∈ I, w l * A l i) = 0 := by rw [hrow, ← hx, hs]; ring
  have h₂ : (∑ l ∈ I, w l * A l j) = 0 := by rw [hrow, ← hy, hs]; ring
  have hpos := hp.2 w ⟨m, hsub hm, by rw [hw m hm]; exact hvm⟩
  rw [sum_comm] at hpos
  simp only [← sum_mul] at hpos
  rw [hsum, h₁, h₂, zero_mul, zero_mul, add_zero, add_zero] at hpos
  rw [sum_comm]
  refine hpos.trans_eq (sum_congr rfl fun k hk => ?_)
  rw [hrow, hw k hk, hp.1 j hj k (hsub hk), hp.1 i hi k (hsub hk)]
  change _ = ∑ l ∈ R, v l * conditional A i j l k * v k
  unfold x y
  rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [conditional, correction_eq hs]
  ring

end PachSelection.Orthant
