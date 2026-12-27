module

public import WProjection
public import WDegree
public import WGramLap

@[expose] public section

/-! A degree-(2r-1) multiplier projects to an outer polynomial of degree
at most r-1. Orthogonality persists on outer degree r by homogeneity. -/
namespace WeakRank.Fischer
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {m r : ℕ}

theorem image_degree (P : MvPolynomial (Ix m) K) (r : ℕ) :
    (substG K m r P).totalDegree ≤ 2 * P.totalDegree := by
  conv_lhs => rw [as_sum P,map_sum]
  apply totalDegree_finsetSum_le
  intro u hu
  have ha := (isHomogeneous_monomial (P.coeff u) (rfl : u.degree = u.degree)).aeval
    (fun a : Ix m => gram K r a.1 a.2) (fun a => Drop.gram_homogeneous K r a.1 a.2)
  by_cases h : substG K m r (monomial u (P.coeff u)) = 0
  · simp [h]
  exact (ha.totalDegree h).le.trans (Nat.mul_le_mul_left 2 (le_totalDegree hu))

private theorem against_top {p : Poly K m r} (hp : p.totalDegree < 2*r)
    {u : Ix m →₀ ℕ} (hu : u.degree = r) (c : K) :
    pair p (substG K m r (monomial u c)) = 0 := by
  have ht := (isHomogeneous_monomial c hu).aeval (fun a : Ix m => gram K r a.1 a.2)
    (fun a => Drop.gram_homogeneous K r a.1 a.2)
  refine sum_eq_zero fun v hv => ?_
  have hv' : v.degree < 2*r := (le_totalDegree hv).trans_lt hp
  have hz : (substG K m r (monomial u c)).coeff v = 0 := by
    by_contra h
    apply hv'.ne
    rw [Finsupp.degree_eq_weight_one]
    exact ht h
  rw [hz,mul_zero]

theorem filtered_project [CharZero K] {p : Poly K m r} (hp : p.totalDegree < 2*r) :
    ∃ P : MvPolynomial (Ix m) K, P.totalDegree < r ∧
      ∀ Q : MvPolynomial (Ix m) K, Q.totalDegree ≤ r →
        pair (substG K m r P) (substG K m r Q) = pair p (substG K m r Q) := by
  obtain ⟨P,hP,he⟩ := project p (Nat.sub_le r 1)
  have hlt : P.totalDegree < r := by omega
  refine ⟨P,hlt,fun Q hQ => ?_⟩
  rw [as_sum Q,map_sum,pair_sum,pair_sum]
  refine sum_congr rfl fun u hu => ?_
  have ha : u.degree ≤ r := (le_totalDegree hu).trans hQ
  rcases ha.eq_or_lt with h | h
  · have hl := image_degree P r
    rw [against_top (by omega : (substG K m r P).totalDegree < 2*r) h,against_top hp h]
  · exact he _ ((totalDegree_monomial_le _ _).trans (show u.degree ≤ r-1 by omega))

theorem equation_pair (A : Matrix (Fin m) (Fin m) K) (a : Ix m) (p : Poly K m r)
    (P : MvPolynomial (Ix m) K) (hr : 1 ≤ r)
    (he : ∀ Q : MvPolynomial (Ix m) K, Q.totalDegree ≤ r →
      pair (substG K m r P) (substG K m r Q) = pair p (substG K m r Q))
    (Q : MvPolynomial (Ix m) K) (hQ : Q.totalDegree ≤ r) :
    pair (substG K m r (P * (X a - C (A a.1 a.2)))) (substG K m r Q) =
      pair (p * eqn A r a.1 a.2) (substG K m r Q) := by
  obtain ⟨R,hR,hΔ⟩ := gram_laplace (d := r-1) Q r a.1 a.2 (by omega)
  change laplace a.1 a.2 (substG K m r Q) = substG K m r R at hΔ
  have hg : substG K m r (X a - C (A a.1 a.2)) = eqn A r a.1 a.2 := by
    simp [substG,eqn]
  have aux (z t : Poly K m r) : pair (z * eqn A r a.1 a.2) t =
      pair z (laplace a.1 a.2 t) - A a.1 a.2 * pair z t := by
    rw [mul_comm,eqn,sub_mul,sub_eq_add_neg,← neg_one_smul K (C _ * z),commute,pair_add,
      pair_smul,← smul_eq_C_mul,pair_smul,commute t (gram _ _ _ _ * _),gram_adjoint,commute t z]
    ring
  rw [map_mul,hg,aux,aux,hΔ,he R (by omega),he Q hQ]

end
end WeakRank.Fischer

#print axioms WeakRank.Fischer.filtered_project
#print axioms WeakRank.Fischer.equation_pair
