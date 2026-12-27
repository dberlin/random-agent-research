module

public import WUpperReduction

@[expose] public section

/-! Theorem 1(1). Descend through minors indexed by arbitrary column tuples.
The initial width `r + 1` forces a repeated column, and the terminal empty
minor is `1`. Thus a single cofactor step also handles the two endpoints. -/

namespace WeakRank
open Finset MvPolynomial
noncomputable section

variable {K : Type*} [Field K] {m r s D : ℕ} {A : Matrix (Fin m) (Fin m) K}

namespace Upper

private theorem pcSum {ι : Type*} (S : Finset ι) (f : ι → Poly K m r)
    (h : ∀ i, PC A r D (f i)) : PC A r D (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero
  | @insert i S hi ih => rw [sum_insert hi]; exact .add (h i) ih

private theorem pcC (c : K) {p : Poly K m r} (hp : PC A r D p) : PC A r D (C c * p) := by
  rw [MvPolynomial.C_mul']; exact .smul c hp

private theorem pcSub {p q : Poly K m r} (hp : PC A r D p) (hq : PC A r D q) :
    PC A r D (p - q) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using hp.add (hq.smul (-1 : K))

theorem reduced_pc (A : Matrix (Fin m) (Fin m) K) (r : ℕ) (b : Fin m → K) (i : Fin m)
    (hd : 2 ≤ D) : PC A r D (reduced A r b i) := by
  apply pcSum
  intro j
  exact pcC _ (.ax i j ((eqn_degree _ _ _ _).trans hd))

private theorem pcLinY (b : Fin m → K) (k : Fin r) {p : Poly K m r}
    (hp : PC A r D p) (hd : p.totalDegree < D) : PC A r D (p * linY b k) := by
  unfold linY
  rw [mul_sum]
  apply pcSum
  intro j
  rw [mul_comm p, mul_assoc]
  exact pcC _ (.mulX (.inr (k,j)) hp hd)

/-- Repeated indices are permitted. In particular, one cofactor expansion
covers every replacement column, including those giving zero determinants. -/
def minor (K : Type*) [Field K] (I : Fin s → Fin m) (J : Fin s → Fin r) : Poly K m r :=
  Matrix.det (Matrix.of fun i j => x K (I i) (J j))

def cofactor (K : Type*) [Field K] (I : Fin (s + 1) → Fin m) (J : Fin s → Fin r)
    (i : Fin (s + 1)) : Poly K m r := C ((-1 : K) ^ (i : ℕ)) * minor K (I ∘ i.succAbove) J

theorem expand (I : Fin (s + 1) → Fin m) (J : Fin (s + 1) → Fin r) :
    minor K I J = ∑ i, cofactor K I (J ∘ Fin.succ) i * x K (I i) (J 0) := by
  rw [minor, Matrix.det_succ_column_zero]
  apply sum_congr rfl
  intro i _
  rw [cofactor, map_pow, map_neg, map_one, mul_right_comm]
  rfl

theorem minor_degree (I : Fin s → Fin m) (J : Fin s → Fin r) : (minor K I J).totalDegree ≤ s := by
  induction s with
  | zero => simp [minor]
  | succ s ih =>
    rw [expand]
    apply totalDegree_finsetSum_le
    intro i _
    refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · unfold cofactor
      apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      exact ih _ _
    · simp [x]

/-- Multiplication by a determinant, using only single indeterminates and
field-linear combinations, with the degree checked at each multiplication. -/
theorem pc_mul_minor (I : Fin s → Fin m) (J : Fin s → Fin r)
    {p : Poly K m r} (hp : PC A r D p) (hd : s + p.totalDegree ≤ D) :
    PC A r D (minor K I J * p) := by
  induction s generalizing p with
  | zero => simpa [minor] using hp
  | succ s ih =>
    rw [expand, sum_mul]
    apply pcSum
    intro i
    rw [cofactor, mul_assoc, mul_assoc]
    apply pcC
    apply ih
    · exact .mulX (.inl (I i, J 0)) hp (by omega)
    · have h := totalDegree_mul (x K (I i) (J 0)) p
      have e : (x K (I i) (J 0)).totalDegree = 1 := totalDegree_X _
      omega

/-- The degree-`2` right-inverse equations contract against the cofactors to
leave a smaller minor. The head column ranges over *all* `r` choices. -/
private theorem contract (I : Fin (s + 1) → Fin m) (J : Fin s → Fin r)
    (b : Fin m → K) (hb : ∀ i, ∑ j, A (I i) j * b j = if i = 0 then 1 else 0) :
    (∑ i, cofactor K I J i * reduced A r b (I i)) =
      (∑ k, minor K I (Fin.cons k J) * linY b k) - minor K (I ∘ Fin.succ) J := by
  have e (k : Fin r) : minor K I (Fin.cons k J) = ∑ i, cofactor K I J i * x K (I i) k := by
    have tail : (Fin.cons k J : Fin (s + 1) → Fin r) ∘ Fin.succ = J := by
      funext i; simp
    rw [expand, tail, Fin.cons_zero]
  simp only [reduced_eq, hb, mul_sub, sum_sub_distrib, mul_sum, e, sum_mul]
  congr 1
  · rw [sum_comm]
    simp only [mul_assoc]
  · simp [apply_ite C, mul_ite, cofactor]

/-- One descent step. At `s = r` it derives the maximal minors. At `s = 0`
it derives the unit from the one-row minors. -/
theorem descend (I : Fin (s + 1) → Fin m) (hi : LinearIndependent K (A.row ∘ I)) (hs : s ≤ r)
    (h : ∀ J : Fin (s + 1) → Fin r, PC A r (r + 2) (minor K I J)) (J : Fin s → Fin r) :
    PC A r (r + 2) (minor K (I ∘ Fin.succ) J) := by
  obtain ⟨b,hb⟩ := right_inverse A I hi (fun i => if i = 0 then 1 else 0)
  have hc : PC A r (r + 2) (∑ i, cofactor K I J i * reduced A r b (I i)) := by
    apply pcSum
    intro i
    rw [cofactor, mul_assoc]
    exact pcC _ (pc_mul_minor _ _ (reduced_pc _ _ _ _ (by omega))
      (Nat.add_le_add hs (reduced_degree _ _ _ _)))
  have hm : PC A r (r + 2) (∑ k, minor K I (Fin.cons k J) * linY b k) := by
    apply pcSum
    intro k
    exact pcLinY _ _ (h _) ((minor_degree _ _).trans_lt (by omega))
  rw [contract I J b hb] at hc
  simpa only [sub_sub_cancel] using pcSub hm hc

private theorem finish (I : Fin s → Fin m) (hi : LinearIndependent K (A.row ∘ I))
    (hs : s ≤ r + 1) (h : ∀ J : Fin s → Fin r, PC A r (r + 2) (minor K I J)) :
    PC A r (r + 2) 1 := by
  induction s with
  | zero => simpa [minor] using h Fin.elim0
  | succ s ih =>
    exact ih (I ∘ Fin.succ) (hi.comp Fin.succ (Fin.succ_injective s)) (by omega)
      (descend I hi (by omega) h)

end Upper

/-- Theorem 1(1): dynamic degree `r + 2` suffices over every field. -/
theorem pc_upper (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (ha : r < A.rank) :
    PC A r (r + 2) 1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  obtain ⟨I,hi⟩ := Upper.independent_rows A ha
  apply Upper.finish I hi le_rfl
  intro J
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt J (by simp)
  have e : Upper.minor K I J = 0 := by
    apply Matrix.det_zero_of_column_eq hij
    intro k
    simp [he]
  rw [e]
  exact .zero

#print axioms pc_upper

end
end WeakRank
