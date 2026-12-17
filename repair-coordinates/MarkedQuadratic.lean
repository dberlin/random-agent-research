import PolynomialShattering

/-! The quadratic certificate with a prescribed dense subset of the zero set. -/
namespace Repair
open MvPolynomial
open scoped Classical

/-- Theorem 2: the degree-nine-times-deficiency bound retains a hit in `A`,
not just an unspecified common zero. -/
theorem marked_quadratic_polynomial {n m : ℕ} (P : System n m)
    (h : ∀ i, (P i).totalDegree ≤ 2) (a : ℝ) (A : Finset (Fin n → 𝔽))
    (sub : A ⊆ zeros P) (hd : (2:ℝ)^((n:ℝ)-a) ≤ A.card) :
    ∃ Q : MvPolynomial (Fin n) 𝔽, (Q.totalDegree:ℝ) ≤ 9*a ∧
      (∃ x ∈ A, eval x Q ≠ 0) ∧ ∀ x, x ∉ zeros P → eval x Q = 0 := by
  have eq := congrFun (zero_eq P)
  have hF := vector_degree (F := fun x i => eval x (P i)) (fun i => eval_degree _ (h i))
  obtain ⟨k,p,hk,hp,hit,support⟩ := marked_quadratic_cert _ hF (fun x => x ∈ A) a
    (fun x hx => (eq x).mp (sub hx)) (dense_card hd)
  exact marked_interpolation ⟨k,p,hk,hp,hit,fun x hx => (eq x).mpr (support x hx)⟩

#print axioms marked_quadratic_polynomial
end Repair
