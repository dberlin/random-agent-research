module
public import RepairCone
@[expose] public section
noncomputable section
namespace SignedRepair.Finite
open Finset Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

/-- Magnitude bits for a signed minor with at most D rows. -/
def bits (D b : ℕ) := D*D + (D+b)*D

theorem small_det (A : Matrix I I ℤ) {D b : ℕ} (hi : Fintype.card I ≤ D)
    (h : ∀ i j, |A i j| ≤ (D : ℤ) * 2^b) : |A.det| ≤ (2:ℤ)^bits D b := by
  let N := Fintype.card I
  have hp (σ : Equiv.Perm I) : |((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ∏ i, A (σ i) i| ≤
      (2:ℤ)^((D+b)*D) := by
    have he : |((Equiv.Perm.sign σ : ℤˣ) : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with he|he <;> simp [he]
    rw [abs_mul,he,one_mul,Finset.abs_prod]
    have hd : (D:ℤ) ≤ 2^D := by exact_mod_cast (Nat.lt_two_pow_self (n := D)).le
    have hh (i : I) (_ : i ∈ univ) : |A (σ i) i| ≤ (2:ℤ)^(D+b) := by
      rw [pow_add]; exact (h _ _).trans (mul_le_mul_of_nonneg_right hd (by positivity))
    have hs (s : Finset I) : (∏ i ∈ s, |A (σ i) i|) ≤ ((2:ℤ)^(D+b))^s.card := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [prod_insert hi,card_insert_of_notMem hi,pow_succ']
        exact mul_le_mul (hh i (mem_univ _)) ih (prod_nonneg fun _ _ => abs_nonneg _) (by positivity)
    apply (hs univ).trans
    rw [card_univ,← pow_mul]
    gcongr; norm_num
  have hf : N.factorial ≤ 2^(D*D) := by
    apply (Nat.factorial_le_pow N).trans
    rw [pow_mul]
    exact (Nat.pow_le_pow_left (hi.trans (Nat.lt_two_pow_self.le)) N).trans
      (Nat.pow_le_pow_right (by positivity) hi)
  rw [det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul _ _ _ (fun σ _ => hp σ)).trans
  rw [nsmul_eq_mul,card_univ,Fintype.card_perm,bits,pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (by positivity)

def realMatrix (A : Matrix I I ℤ) : Matrix I I ℝ := A.map (Int.castRingHom ℝ)

theorem cramer_data (A : Matrix I I ℤ) (y : I → ℤ) (v : I → ℝ) {D b : ℕ}
    (hi : Fintype.card I ≤ D) (hA : ∀ i j, |A i j| ≤ (D : ℤ)*2^b)
    (hy : ∀ i, |y i| ≤ (D:ℤ)*2^b)
    (hin : Function.Injective (realMatrix A).mulVec)
    (he : realMatrix A *ᵥ v = fun i => (y i : ℝ)) :
    ∃ (d : ℤ) (w : I → ℤ), 0 < d ∧ d ≤ 2^bits D b ∧
      ∀ i, |w i| ≤ (2:ℤ)^bits D b ∧ (w i : ℝ) = d * v i := by
  have had : ((A.det : ℤ) : ℝ) = (realMatrix A).det := by
    simpa only [realMatrix,RingHom.mapMatrix_apply,Int.coe_castRingHom] using (Int.castRingHom ℝ).map_det A
  have hn : A.det ≠ 0 := by
    have h := ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hin)).ne_zero
    intro hz; rw [← had,hz,Int.cast_zero] at h; contradiction
  have hm (i) : (A.cramer y i : ℝ) = (A.det : ℝ) * v i := by
    have hmap : realMatrix (A.updateCol i y) = (realMatrix A).updateCol i (fun j => (y j : ℝ)) := by
      ext u z; simp [realMatrix,Matrix.updateCol_apply]
    have hcr : (realMatrix A).cramer (fun j => (y j : ℝ)) = (realMatrix A).det • v := by
      apply hin; rw [Matrix.mulVec_cramer,Matrix.mulVec_smul,he]
    rw [Matrix.cramer_apply,had]
    have hid : ((A.updateCol i y).det : ℝ) = (realMatrix (A.updateCol i y)).det := by
      simpa only [realMatrix,RingHom.mapMatrix_apply,Int.coe_castRingHom] using
        (Int.castRingHom ℝ).map_det (A.updateCol i y)
    rw [hid,hmap,← Matrix.cramer_apply,hcr]; rfl
  have hb (i) : |A.cramer y i| ≤ (2:ℤ)^bits D b := by
    rw [Matrix.cramer_apply]
    apply small_det _ hi; intro j k; rw [Matrix.updateCol_apply]; split
    · exact hy _
    · exact hA _ _
  have ha := small_det A hi hA
  rcases lt_or_gt_of_ne hn with h|h
  · rw [abs_of_neg h] at ha
    exact ⟨-A.det,fun i => -A.cramer y i,neg_pos.mpr h,ha,fun i =>
      ⟨by rw [abs_neg]; exact hb i, by rw [Int.cast_neg,Int.cast_neg,hm,neg_mul]⟩⟩
  · rw [abs_of_pos h] at ha
    exact ⟨A.det,A.cramer y,h,ha,fun i => ⟨hb i,hm i⟩⟩

/-- Use the Gram system rather than choosing a maximal minor. -/
theorem integerize (A : I → J → ℤ) (v : I → ℝ) (u : J → ℤ) {b : ℕ}
    (ha : ∀ i j, |A i j| ≤ 1) (hu : ∀ j, |u j| ≤ (2:ℤ)^b)
    (hl : LinearIndependent ℝ (fun i j => (A i j : ℝ)))
    (he : ∀ j, (∑ i, v i * (A i j : ℝ)) = (u j : ℝ)) :
    ∃ (d : ℤ) (w : I → ℤ), 0 < d ∧ d ≤ 2^bits (Fintype.card J) b ∧
      ∀ i, |w i| ≤ (2:ℤ)^bits (Fintype.card J) b ∧ (w i : ℝ) = d * v i := by
  let R : Matrix J I ℝ := Matrix.of fun j i => (A i j : ℝ)
  let H : Matrix I I ℤ := Matrix.of fun i k => ∑ j, A i j * A k j
  let y (i) := ∑ j, A i j * u j
  have hR : Function.Injective R.mulVec := Matrix.mulVec_injective_iff.mpr hl
  have hr : realMatrix H = Rᵀ * R := by ext i k; simp [realMatrix,H,R,Matrix.mul_apply]
  have hin : Function.Injective (realMatrix H).mulVec := by
    rw [hr]; intro x z hz
    have hz' : Rᵀ *ᵥ R *ᵥ (x-z) = 0 := by rw [mulVec_mulVec,mulVec_sub,hz,sub_self]
    have hh := congrArg (fun y => (x-z) ⬝ᵥ y) hz'
    change (x-z) ⬝ᵥ (Rᵀ *ᵥ R *ᵥ (x-z)) = (x-z) ⬝ᵥ (0 : I → ℝ) at hh
    rw [dotProduct_mulVec,vecMul_transpose,dotProduct_zero,dotProduct_self_eq_zero] at hh
    rw [mulVec_sub,sub_eq_zero] at hh
    exact hR hh
  have hrv : R *ᵥ v = fun j => (u j : ℝ) := by
    funext j; simp only [R,mulVec,dotProduct,of_apply,mul_comm]; simpa only [mul_comm] using he j
  have hh : realMatrix H *ᵥ v = fun i => (y i : ℝ) := by
    rw [hr,← mulVec_mulVec,hrv]; funext i; simp [mulVec,dotProduct,R,y]
  have bound (i : I) (f : J → ℤ) (hf : ∀ j, |f j| ≤ 2^b) :
      |∑ j, A i j * f j| ≤ (Fintype.card J : ℤ) * 2^b := by
    apply (abs_sum_le_sum_abs _ _).trans
    have ht (j) (_ : j ∈ univ) : |A i j * f j| ≤ 2^b := by
      rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (ha _ _)).trans (hf j)
    simpa only [card_univ,nsmul_eq_mul] using sum_le_card_nsmul univ _ _ ht
  have hi : Fintype.card I ≤ Fintype.card J := by simpa [Module.finrank_pi] using hl.fintype_card_le_finrank
  exact cramer_data H y v hi (fun i k => bound i (A k) (fun j => (ha k j).trans (one_le_pow₀ (by norm_num))))
    (fun i => bound i u hu) hin hh
end SignedRepair.Finite
