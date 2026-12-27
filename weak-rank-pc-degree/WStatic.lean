module

public import WRank
public import WUpperReduction

@[expose] public section

/-! Theorem 1(3), upper bound. Expand a determinant after applying the right
inverse on a set of independent rows. A telescoping product identity certifies
the difference from the identity determinant term by term, before cancellation.
The rectangular factorization makes the determinant vanish over any field. -/

namespace WeakRank
open Finset MvPolynomial Upper
noncomputable section

variable {K : Type*} [Field K] {m r D E : ℕ} {A : Matrix (Fin m) (Fin m) K}

namespace Static

private theorem ns_zero : NS A r D 0 := by
  refine ⟨fun _ => 0, ?_, ?_⟩ <;> simp

private theorem ns_add {p q : Poly K m r} (hp : NS A r D p) (hq : NS A r D q) :
    NS A r D (p + q) := by
  obtain ⟨f, hf, rfl⟩ := hp
  obtain ⟨g, hg, rfl⟩ := hq
  refine ⟨fun a => f a + g a, fun a => ?_, ?_⟩
  · rw [add_mul]
    exact (totalDegree_add _ _).trans (max_le (hf a) (hg a))
  · simp only [add_mul, sum_add_distrib]

private theorem ns_sum {ι : Type*} (s : Finset ι) (f : ι → Poly K m r)
    (h : ∀ i, NS A r D (f i)) : NS A r D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact ns_zero
  | @insert i s hi ih => rw [sum_insert hi]; exact ns_add (h i) ih

private theorem ns_mul {p q : Poly K m r} (hp : NS A r D p) (hd : q.totalDegree + D ≤ E) :
    NS A r E (q * p) := by
  obtain ⟨f,hf,rfl⟩ := hp
  refine ⟨fun a => q * f a, fun a => ?_, ?_⟩
  · rw [mul_assoc]
    exact (totalDegree_mul _ _).trans ((Nat.add_le_add_left (hf a) _).trans hd)
  · simp only [mul_sum, mul_assoc]

private theorem ns_reduced (A : Matrix (Fin m) (Fin m) K) (r : ℕ) (b : Fin m → K) (i : Fin m) :
    NS A r 2 (reduced A r b i) := by
  refine ⟨fun a => if a.1 = i then C (b a.2) else 0, fun a => ?_, ?_⟩
  · dsimp only
    split
    · apply (totalDegree_mul _ _).trans
      rw [totalDegree_C, zero_add]
      apply (totalDegree_sub_C_le _ _).trans
      apply totalDegree_finsetSum_le
      intro k _
      exact (totalDegree_mul _ _).trans (by simp [x, y])
    · simp
  · rw [Fintype.sum_prod_type, sum_comm]
    simp [reduced, ite_mul]

/-- Replace factors one at a time. The induction simultaneously controls the
unmodified product, which multiplies one additional quadratic equation. -/
private theorem ns_product {ι : Type*} (s : Finset ι) (p z : ι → Poly K m r)
    (hp : ∀ i, (p i).totalDegree ≤ 2) (hz : ∀ i, (z i).totalDegree = 0)
    (h : ∀ i, NS A r 2 (p i - z i)) :
    (∏ i ∈ s, p i).totalDegree ≤ 2 * s.card ∧
      NS A r (2 * s.card) ((∏ i ∈ s, p i) - ∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, sub_self, card_empty, mul_zero]; exact ⟨by simp, ns_zero⟩
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, card_insert_of_notMem hi]
    constructor
    · exact (totalDegree_mul _ _).trans ((Nat.add_le_add (hp i) ih.1).trans (by omega))
    · rw [show p i * (∏ j ∈ s, p j) - z i * (∏ j ∈ s, z j) =
          (∏ j ∈ s, p j) * (p i - z i) + z i * ((∏ j ∈ s, p j) - ∏ j ∈ s, z j) by ring]
      exact ns_add (ns_mul (h i) (by have := ih.1; omega)) (ns_mul ih.2 (by rw [hz]; omega))

private theorem ns_det {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι (Poly K m r))
    (hp : ∀ i j, (M i j).totalDegree ≤ 2)
    (h : ∀ i j, NS A r 2 (M i j - (1 : Matrix ι ι (Poly K m r)) i j)) :
    NS A r (2 * Fintype.card ι) (M.det - 1) := by
  let Z := (1 : Matrix ι ι (Poly K m r))
  have hz (i j) : (Z i j).totalDegree = 0 := by
    simp only [Z, Matrix.one_apply]; split <;> simp
  rw [← show Z.det = 1 from Matrix.det_one, Matrix.det_apply', Matrix.det_apply', ← sum_sub_distrib]
  apply ns_sum
  intro σ
  rw [← mul_sub]
  have hs := (ns_product univ (fun i => M (σ i) i) (fun i => Z (σ i) i)
    (fun i => hp _ _) (fun i => hz _ _) (fun i => h _ _)).2
  rw [card_univ] at hs
  refine ns_mul hs ?_
  rw [← map_intCast (C : K →+* Poly K m r), totalDegree_C, zero_add]

/-- Expand the product by its intermediate indices. Every choice repeats an
index and therefore produces a determinant with two identical columns. -/
private theorem det_rectangular {R : Type*} [CommRing R]
    (U : Matrix (Fin (r+1)) (Fin r) R) (V : Matrix (Fin r) (Fin (r+1)) R) :
    (U * V).det = 0 := by
  simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
  rw [sum_comm]
  apply sum_eq_zero
  intro f _
  let W := U.submatrix id f
  have hw : W.det = 0 := by
    obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
    apply Matrix.det_zero_of_column_eq hij
    intro k
    simp [W,he]
  rw [← zero_mul (∏ i, V (f i) i), ← hw, Matrix.det_apply', sum_mul]
  exact sum_congr rfl fun σ _ => by rw [prod_mul_distrib, mul_assoc]; rfl

end Static

/-- The weak rank principle has a static certificate of degree at most `2r+2`
over every field. -/
theorem ns_upper (A : Matrix (Fin m) (Fin m) K) (_hr : 1 ≤ r) (ha : r < A.rank) :
    NS A r (2*r+2) 1 := by
  obtain ⟨I,hi⟩ := independent_rows A ha
  choose b hb using fun j : Fin (r+1) => right_inverse A I hi (fun i => if i = j then 1 else 0)
  let U : Matrix (Fin (r+1)) (Fin r) (Poly K m r) := Matrix.of fun i k => x K (I i) k
  let V : Matrix (Fin r) (Fin (r+1)) (Poly K m r) := Matrix.of fun k j => linY (b j) k
  let Z := (1 : Matrix (Fin (r+1)) (Fin (r+1)) (Poly K m r))
  have he (i j) : (U * V) i j - Z i j = reduced A r (b j) (I i) := by
    simp only [reduced_eq, hb, Matrix.mul_apply, U, V, Matrix.of_apply, Z, Matrix.one_apply,
      apply_ite C, map_one, map_zero]
  have hd (i j) : ((U * V) i j).totalDegree ≤ 2 := by
    nth_rw 1 [← sub_add_cancel ((U * V) i j) (Z i j)]
    rw [he]
    refine (totalDegree_add _ _).trans (max_le (reduced_degree _ _ _ _) ?_)
    simp only [Z, Matrix.one_apply]; split <;> simp
  have h := Static.ns_det (A := A) (U * V) hd (fun i j => by
    rw [he]; exact Static.ns_reduced _ _ _ _)
  rw [Static.det_rectangular, Fintype.card_fin, zero_sub] at h
  have h' := Static.ns_mul (q := C (-1 : K)) (E := 2*r+2) h (by rw [totalDegree_C]; omega)
  simpa using h'

#print axioms ns_upper

end
end WeakRank
