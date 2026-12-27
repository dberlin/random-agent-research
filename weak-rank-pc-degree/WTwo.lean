module

public import WInverse

@[expose] public section

/-! Tightness at size two. Cofactors force the reverse error to be scalar.
The last step uses the forward equation again instead of dividing by two. -/
namespace WeakRank
open Finset MvPolynomial
noncomputable section
namespace Two
variable {K : Type*} [Field K]
local notation "Id₂" => (1 : Matrix (Fin 2) (Fin 2) K)
local notation "Proves" => PC Id₂ 2 4

private theorem sub {p q : Poly K 2 2} (hp : Proves p) (hq : Proves q) : Proves (p-q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hp.add (hq.smul (-1 : K))

private def cof (K : Type*) [Field K] (a b : Fin 2) (p : Ix 2) : Poly K 2 2 :=
  (if a = p.1 then x K (1-a) (1-a) else -x K a p.1) *
  (if p.2 = b then y K (1-b) (1-b) else -y K p.2 b)

private def entry (K : Type*) [Field K] (a b : Fin 2) : Poly K 2 2 :=
  ∑ p : Ix 2, cof K a b p * eqn (1 : Matrix (Fin 2) (Fin 2) K) 2 p.1 p.2

private theorem entry_pc (a b : Fin 2) : Proves (entry K a b) := by
  apply NS.toPC
  refine ⟨cof K a b,?_,rfl⟩
  intro p
  refine (totalDegree_mul _ _).trans ?_
  rw [Drop.degree Id₂ (by decide : 1 ≤ 2)]
  unfold cof
  refine Nat.add_le_add_right ((totalDegree_mul _ _).trans ?_) 2
  split_ifs <;> simp [x,y]

private theorem off (a b : Fin 2) (h : a ≠ b) : Proves (reverseEq K a b) := by
  have he : reverseEq K a b = entry K a b := by
    fin_cases a <;> fin_cases b <;> try exact (h rfl).elim
    all_goals
      simp [entry,Fintype.sum_prod_type,Fin.sum_univ_two,cof,eqn,gram,reverseEq,
        Matrix.one_apply]
      ring
  rw [he]; exact entry_pc _ _

private theorem diag : Proves (reverseEq K 0 0 - reverseEq K 1 1) := by
  have he : reverseEq K 0 0 - reverseEq K 1 1 = entry K 0 0 - entry K 1 1 := by
    simp [entry,Fintype.sum_prod_type,Fin.sum_univ_two,cof,eqn,gram,reverseEq,Matrix.one_apply]
    ring
  rw [he]; exact sub (entry_pc _ _) (entry_pc _ _)

private theorem times (i : Fin 2) : Proves (x K 0 i * reverseEq K 0 0) := by
  -- (XY - I)X = X(YX - I); the multiplier has to be an entry of X.
  have hm (j : Fin 2) : Proves (x K j i * eqn Id₂ 2 0 j) := by
    have hd := Drop.degree Id₂ (by decide : 1 ≤ 2) 0 j
    exact .mulX (.inl (j,i)) (.ax _ _ (by omega)) (by omega)
  have hs := (hm 0).add (hm 1)
  fin_cases i
  · have ht := PC.mulX (.inl (0,1)) (off (K := K) 1 0 (by decide))
      ((reverse_degree K 1 0).trans_lt (by decide))
    convert sub hs ht using 1
    simp [x,y,eqn,gram,reverseEq,Fin.sum_univ_two]
    ring
  · have ht := PC.mulX (.inl (0,0)) (off (K := K) 0 1 (by decide))
      ((reverse_degree K 0 1).trans_lt (by decide))
    have hd := PC.mulX (.inl (0,1)) (diag (K := K))
      ((totalDegree_sub _ _).trans_lt ((max_le (reverse_degree K 0 0)
        (reverse_degree K 1 1)).trans_lt (by decide)))
    convert (sub hs ht).add hd using 1
    simp [x,y,eqn,gram,reverseEq,Fin.sum_univ_two]
    ring

private theorem scalar : Proves (reverseEq K 0 0) := by
  have hy (i : Fin 2) : Proves (y K i 0 * (x K 0 i * reverseEq K 0 0)) := by
    apply PC.mulX (.inr (i,0)) (times i)
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [x,totalDegree_X]
    have := reverse_degree K (0 : Fin 2) 0
    omega
  have he : Proves (reverseEq K 0 0 * eqn Id₂ 2 0 0) := by
    have hd := Drop.degree Id₂ (by decide : 1 ≤ 2) 0 0
    have hp : NS Id₂ 2 2 (eqn Id₂ 2 0 0) := NS.ax _ _ hd.le
    obtain ⟨q,hq,h⟩ := hp
    apply NS.toPC
    refine ⟨fun a => reverseEq K 0 0 * q a,?_,?_⟩
    · intro a
      rw [mul_assoc]
      exact (totalDegree_mul _ _).trans (Nat.add_le_add (reverse_degree K 0 0) (hq a))
    · simp only [mul_assoc,← mul_sum,← h]
  convert sub ((hy 0).add (hy 1)) he using 1
  simp [eqn,gram,Fin.sum_univ_two]
  ring

end Two

theorem inverse_two (K : Type*) [Field K] (a b : Fin 2) :
    PC (1 : Matrix (Fin 2) (Fin 2) K) 2 4 (reverseEq K a b) := by
  by_cases h : a = b
  · subst b
    fin_cases a
    · exact Two.scalar
    · simpa using Two.sub (Two.scalar (K := K)) Two.diag
  · exact Two.off _ _ h

#print axioms inverse_two
end
end WeakRank
