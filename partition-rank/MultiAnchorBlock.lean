module

public import MultiAnchorLift

@[expose] public section
noncomputable section
namespace Anchor.Multi
open Classical Matrix Finset

variable {I : Type} [Fintype I] {F : Type*} [Field F] {n : I → ℕ} {r c : ℕ}

/-- Common certificate for both prices: the designated minor is square of
size `2^k c` and invertible already over the ground field. -/
def Block (F : Type*) [Field F] (n : I → ℕ) (r c : ℕ) :=
  ∃ (W J : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Fintype J) (_ : DecidableEq J)
    (T : Tensor n W F) (pos : J → Row n × W),
    Fintype.card W = r ∧ Fintype.card J = 2 ^ Fintype.card I * c ∧
    T (base n) = 1 ∧ Boxes T r ∧ Presents T clear c ∧ ∃ D, minor pos T * D = 1

theorem Block.exact (h : Block F n r c) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (T : Tensor n W F),
      Fintype.card W = r ∧ T (base n) = 1 ∧ Full T ∧ disjointRank T = r ∧
      borderRank T = c ∧ essentialRank T = c := by
  obtain ⟨W,J,fW,dW,fJ,dJ,T,pos,w,j,one,box,price,inv⟩ := h
  have full : Full T := ⟨by simp [one],(show disjointRank T ≤ r from Nat.find_min' _ box).trans_eq w.symm⟩
  have lower := border_obstruction (border_spec T) pos inv
  rw [j] at lower
  have le : c ≤ borderRank T := Nat.le_of_mul_le_mul_left lower (by positivity)
  have up : essentialRank T ≤ c := Nat.find_min' _ price
  exact ⟨W,fW,dW,T,w,one,full,full.eq.trans w,le_antisymm ((border_le T).trans up) le,
    le_antisymm up (le.trans (border_le T))⟩

def price (n : I → ℕ) := 2 * ∏ i, localCost (n i)

theorem price_eq (n : I → ℕ) :
    2 ^ Fintype.card I * price n = 2 ^ ((∑ i, n i)+1) * ∏ i, (n i + 2) := by
  have h : (∏ i, 2 * localCost (n i)) = ∏ i, 2^(n i) * (n i + 2) := prod_congr rfl fun i _ => cost_eq _
  rw [prod_mul_distrib,prod_const,card_univ,prod_mul_distrib,prod_pow_eq_pow_sum] at h
  rw [price,mul_left_comm, h,pow_succ]; ring

theorem block (F : Type*) [Field F] (n : I → ℕ) : Block F n (2 ^ ((∑ i, n i)+1)) (price n) := by
  let z : Coeff F := ⟨0,1⟩
  have hz : z * z = z - 1 := by ext <;> simp [z,QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  choose A one inv box words using fun i => tile (embed F) z hz (n i)
  refine ⟨Space n,Test n × Fin 2,inferInstance,inferInstance,inferInstance,inferInstance,
    assemble A,select,?_,?_,assemble_one A one,?_,assemble_price A (fun _ => Spec) _ words,assemble_inv A inv⟩
  · simp only [Space,Bits,Fintype.card_prod,Fintype.card_pi,prod_const,card_univ,Fintype.card_fin,
      prod_pow_eq_pow_sum,pow_succ]
  · rw [price_eq]
    simp only [Test,Label,Fintype.card_prod,Fintype.card_pi,Fintype.card_sum,Fintype.card_bool,
      Fintype.card_fin,prod_const,card_univ,prod_mul_distrib,prod_pow_eq_pow_sum,pow_succ]
    ring
  · rw [boxes_iff]; intro z
    have h := assemble_price A (fun i x y => Side (z i) true x ∧ Side (z i) false y) _ (fun i => box i (z i))
    rw [prod_pow_eq_pow_sum,mul_comm,← pow_succ] at h
    exact h

end Anchor.Multi
end
