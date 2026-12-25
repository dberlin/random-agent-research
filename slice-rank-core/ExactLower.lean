module
public import ExactVolume
public import TwoListGuardScale
@[expose] public section
noncomputable section
namespace SliceCore.Block.Joint.TwoList.AuxPencil.Stair
open Classical Finset OrbitRows

/-- Theorem 15 with the factor of two in the exponent cleared by squaring.
The threshold and implicit constant depend only on the number of axis pairs. -/
theorem list_lower (F : Type) [Field F] (J : Type) [Fintype J]
    {n m u q : ℕ} (hu : u ≤ 1) (hn : n = 2*m+2+u) (hq : fee m+3 < q) :
    ∃ (X : Fin n → Type) (_ : ∀ i, Fintype (X i)) (L : ℕ)
      (P : Fin L → Pattern (Option (Fin n))) (T : J → Point (axes (J × Point X) X) → F),
      L < q ∧ (∀ i, (P i).parts.card = 2) ∧ (∀ j, ¬ Rectangular.Realizes (T j) P) ∧
      (∀ S, (∀ j, ¬ Rectangular.Realizes (Rect.keep S (T j)) P) →
        Fintype.card J ^ 2 * q ^ power m u ≤ (4*(fee m+3)) ^ power m u * (S none).card ^ 2) ∧
      Fintype.card J ^ 2 * q ^ power m u ≤ (4*(fee m+3)) ^ power m u *
        Module.finrank F (Submodule.span F {f | Rectangular.Essential T none q f}) ^ 2 := by
  obtain ⟨small,large⟩ := scale_bounds (by omega) hq
  have hk : 0 < scale q (fee m+3) := by
    by_contra! h
    rw [show scale q (fee m+3) = 0 by omega] at large
    simp at large
    omega
  obtain ⟨X,fx,⟨K,fK,D,g,φ,len,ne,hg,eq,proper⟩,vol⟩ := construction F hk hu hn
  have short := len.trans_lt small
  obtain ⟨T,bad,full,_,dim⟩ := OrbitRows.obstruction ne J short hg eq proper
  have estimate : Fintype.card J ^ 2 * q ^ power m u ≤ (4*(fee m+3)) ^ power m u *
      (Fintype.card J * volume X univ) ^ 2 := by
    have h := Nat.pow_le_pow_left large (power m u)
    rw [mul_pow,← pow_mul,mul_comm 2,pow_mul] at h
    apply (Nat.mul_le_mul_left (Fintype.card J ^ 2) h).trans
    rw [mul_pow (Fintype.card J),mul_left_comm]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vol 2))
  refine ⟨X,fx,_,patterns (cut ne),T,short,fun i => Cut.two _,bad,?_,?_⟩
  · intro S h
    rw [full S h]
    exact estimate
  · rw [dim]
    exact estimate

#check list_lower
#print axioms list_lower
end SliceCore.Block.Joint.TwoList.AuxPencil.Stair
