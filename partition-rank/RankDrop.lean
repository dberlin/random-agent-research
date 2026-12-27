module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
noncomputable section
namespace PartitionRank.Drop
open Classical Finset Polynomial Matrix

variable {I F : Type*} [Fintype I] [DecidableEq I] [Field F]

/-- Every zero column of the special fiber forces a factor of `X - a`
in the determinant. No nonsingularity at the sample point is required. -/
theorem columns (M : Matrix I I (Polynomial F)) (a : F) (s : Finset I)
    (vanish : ∀ j ∈ s, ∀ i, (M i j).eval a = 0) : (X - C a)^s.card ∣ M.det := by
  rw [det_apply']
  apply dvd_sum
  intro e _
  apply dvd_mul_of_dvd_right
  apply dvd_trans _ (prod_dvd_prod_of_subset s univ (fun i => M (e i) i) (subset_univ _))
  rw [← prod_const]
  apply prod_dvd_prod_of_dvd
  intro i hi
  exact dvd_iff_isRoot.mpr (vanish i hi _)

theorem multiplicity (M : Matrix I I (Polynomial F)) (a : F) :
    (X - C a)^(Fintype.card I - (M.map (evalRingHom a)).rank) ∣ M.det := by
  let N := M.map (evalRingHom a)
  obtain ⟨V,U,e,hv,hu,eq⟩ := N.exists_rank_normal_form
  let f (i : Fin (Fintype.card I - N.rank)) := e.symm (Sum.inr i)
  let s := univ.image f
  have inj : Function.Injective f := fun _ _ he => Sum.inr.inj (e.symm.injective he)
  have card : s.card = Fintype.card I - N.rank := by
    rw [show s = univ.image f from rfl,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  let W := V.map C * M * U.map C
  have mapC (L : Matrix I I F) : (L.map C).map (evalRingHom a) = L := by ext; simp
  have he : W.map (evalRingHom a) = V * N * U := by
    unfold W; rw [Matrix.map_mul,Matrix.map_mul,mapC,mapC]
  have zero (j : I) (hj : j ∈ s) (i : I) : (W i j).eval a = 0 := by
    change W.map (evalRingHom a) i j = 0
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    rw [he,eq,submatrix_apply,show e (f k) = Sum.inr k from e.apply_symm_apply _]
    cases e i <;> rfl
  have drop := columns W a s zero
  unfold W at drop
  rw [det_mul,det_mul,card] at drop
  have unit (L : Matrix I I F) (h : IsUnit L) : IsUnit (L.map C).det := by
    have h' := ((isUnit_iff_isUnit_det L).mp h).map (C : F →+* Polynomial F)
    rw [RingHom.map_det] at h'; exact h'
  apply dvd_trans drop
  have v : (V.map C).det ∣ 1 := (unit V hv).dvd
  have u : (U.map C).det ∣ 1 := (unit U hu).dvd
  simpa using mul_dvd_mul (mul_dvd_mul v (dvd_refl M.det)) u

theorem degree (M : Matrix I I (Polynomial F)) (h : ℕ)
    (hd : ∀ i j, (M i j).natDegree ≤ h) : M.det.natDegree ≤ Fintype.card I * h := by
  rw [det_apply']
  apply natDegree_sum_le_of_forall_le
  intro e _
  apply natDegree_mul_le.trans
  have sign : (((Equiv.Perm.sign e : ℤ) : Polynomial F)).natDegree = 0 := by
    rw [← map_intCast (C : F →+* Polynomial F),natDegree_C]
  rw [sign,zero_add]
  apply (natDegree_prod_le _ _).trans
  simpa using sum_le_sum (s := univ) (fun i _ => hd (e i) i)

/-- A nonzero minor of size `n` and degree at most `h` per entry cannot
have rank at most `b` at `s` distinct points unless `s(n-b) ≤ nh`. -/
theorem estimate (M : Matrix I I (Polynomial F)) (h b : ℕ) (Δ : Finset F)
    (ne : M.det ≠ 0) (hd : ∀ i j, (M i j).natDegree ≤ h)
    (rank : ∀ a ∈ Δ, (M.map (evalRingHom a)).rank ≤ b) :
    Δ.card * (Fintype.card I - b) ≤ Fintype.card I * h := by
  let f (a : F) := (X - C a)^(Fintype.card I - b)
  have dvd : (∏ a ∈ Δ, f a) ∣ M.det := by
    apply Finset.prod_dvd_of_coprime
    · exact fun _ _ _ _ ha => (pairwise_coprime_X_sub_C (Function.injective_id) ha).pow
    · intro a ha
      exact (pow_dvd_pow _ (Nat.sub_le_sub_left (rank a ha) _)).trans (multiplicity M a)
  have nz (a : F) (_ : a ∈ Δ) : f a ≠ 0 := pow_ne_zero _ (X_sub_C_ne_zero a)
  have bound := (natDegree_le_of_dvd dvd ne).trans (degree M h hd)
  rw [natDegree_prod _ _ nz] at bound
  simpa [f,natDegree_pow] using bound

end PartitionRank.Drop
end
