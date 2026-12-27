module

public import WRank

@[expose] public section

namespace WeakRank
open MvPolynomial Finset
noncomputable section

variable {K : Type*} [Field K] {m r d : ℕ}

private lemma lap_degree_drop {P : MvPolynomial (Ix m) K} {a : Ix m}
    (h : pderiv a P ≠ 0) : (pderiv a P).totalDegree + 1 ≤ P.totalDegree := by
  obtain ⟨s, hs, he⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.mpr h)
    (fun s => s.sum fun _ e => e)
  rw [mem_support_iff, coeff_pderiv] at hs
  have ht := le_totalDegree (p := P) (s := s + Finsupp.single a 1)
    (mem_support_iff.mpr (left_ne_zero_of_mul hs))
  change (pderiv a P).support.sup (fun s => s.sum fun _ e => e) + 1 ≤ _
  rw [he]
  simpa [Finsupp.sum_add_index'] using ht

private lemma lap_chain (P : MvPolynomial (Ix m) K) (t : Var m r)
    (g : Fin m → Ix m) (w : Fin m → Poly K m r)
    (h : ∀ a : Ix m, pderiv t (gram K r a.1 a.2) =
      ∑ u, w u * aeval (fun a : Ix m => gram K r a.1 a.2) (pderiv (g u) (X a : MvPolynomial (Ix m) K))) :
    pderiv t (aeval (fun a : Ix m => gram K r a.1 a.2) P) =
      ∑ u, w u * aeval (fun a : Ix m => gram K r a.1 a.2) (pderiv (g u) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [MvPolynomial.algebraMap_eq]
  | add P Q hp hq => simp only [map_add, hp, hq, mul_add, sum_add_distrib]
  | mul_X P a hp =>
    rw [map_mul, aeval_X, pderiv_mul, hp, h, sum_mul, mul_sum]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, mul_add, sum_add_distrib,
      mul_left_comm, mul_comm]

private lemma lap_chain_y (P : MvPolynomial (Ix m) K) (k : Fin r) (j : Fin m) :
    pderiv (Sum.inr (k,j)) (aeval (fun a : Ix m => gram K r a.1 a.2) P) =
      ∑ u, x K u k * aeval (fun a : Ix m => gram K r a.1 a.2) (pderiv (u,j) P) := by
  apply lap_chain P (.inr (k,j)) (fun u => (u,j)) (fun u => x K u k)
  rintro ⟨a,b⟩
  by_cases hb : b = j <;>
    simp [gram, x, y, map_sum, Pi.single_apply, hb, apply_ite]

private lemma lap_chain_x (P : MvPolynomial (Ix m) K) (k : Fin r) (i : Fin m) :
    pderiv (Sum.inl (i,k)) (aeval (fun a : Ix m => gram K r a.1 a.2) P) =
      ∑ v, y K k v * aeval (fun a : Ix m => gram K r a.1 a.2) (pderiv (i,v) P) := by
  apply lap_chain P (.inl (i,k)) (fun v => (i,v)) (fun v => y K k v)
  rintro ⟨a,b⟩
  by_cases ha : a = i <;>
    simp [gram, x, y, map_sum, Pi.single_apply, ha, apply_ite]

private lemma lap_mixed (P : MvPolynomial (Ix m) K) (k : Fin r) (i j : Fin m) :
    pderiv (Sum.inl (i,k)) (pderiv (Sum.inr (k,j))
      (aeval (fun a : Ix m => gram K r a.1 a.2) P)) =
    aeval (fun a : Ix m => gram K r a.1 a.2) (pderiv (i,j) P) +
      ∑ u, ∑ v, x K u k * y K k v *
        aeval (fun a : Ix m => gram K r a.1 a.2) (pderiv (i,v) (pderiv (u,j) P)) := by
  rw [lap_chain_y, map_sum]
  simp only [pderiv_mul, lap_chain_x, sum_add_distrib, mul_sum, mul_assoc]
  simp [x, Pi.single_apply]

/-- Contracting one pair of derivatives preserves Gram polynomials and lowers
    the bound on the degree in the Gram entries by one. -/
theorem gram_laplace (P : MvPolynomial (Ix m) K) (r : ℕ) (i j : Fin m)
    (hd : P.totalDegree ≤ d+1) :
    ∃ Q : MvPolynomial (Ix m) K, Q.totalDegree ≤ d ∧
      (∑ k : Fin r, pderiv (Sum.inl (i,k)) (pderiv (Sum.inr (k,j))
        (aeval (fun a : Ix m => gram K r a.1 a.2) P))) =
      aeval (fun a : Ix m => gram K r a.1 a.2) Q := by
  refine ⟨(∑ _ : Fin r, pderiv (i,j) P) +
    ∑ u, ∑ v, X (u,v) * pderiv (i,v) (pderiv (u,j) P), ?_, ?_⟩
  · have h₁ (a : Ix m) : (pderiv a P).totalDegree ≤ d := by
      by_cases h : pderiv a P = 0
      · simp [h]
      exact Nat.le_of_succ_le_succ ((lap_degree_drop h).trans hd)
    refine (totalDegree_add ..).trans (max_le (totalDegree_finsetSum_le fun _ _ => h₁ _)
      (totalDegree_finsetSum_le fun u _ => totalDegree_finsetSum_le fun v _ => ?_))
    by_cases h : pderiv (i,v) (pderiv (u,j) P) = 0
    · simp [h]
    refine (totalDegree_mul ..).trans ?_
    rw [totalDegree_X, add_comm]
    exact (lap_degree_drop h).trans (h₁ _)
  · simp only [lap_mixed, sum_add_distrib, map_add, map_sum, map_mul, aeval_X]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    simp only [gram, sum_mul]

#print axioms gram_laplace

end
end WeakRank
