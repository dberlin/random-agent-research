module

public import WRank

@[expose] public section

/-! The Fischer pairing is defined algebraically over the coefficient field.
No complex conjugation, diagonalization or averaging over a group is needed. -/
namespace WeakRank.Fischer
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {σ : Type*} [Fintype σ]

/-- Product of the factorials of the individual exponents. -/
def mass (a : σ →₀ ℕ) : ℕ := ∏ i, (a i).factorial

theorem mass_add (a : σ →₀ ℕ) (i : σ) :
    mass (a + Finsupp.single i 1) = (a i + 1) * mass a := by
  classical
  unfold mass
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase univ (fun j => (a j).factorial)
    (mem_univ i), ← mul_assoc]
  congr 1
  · simp [Nat.factorial_succ]
  · exact prod_congr rfl fun j hj => by
      simp [Finsupp.single_eq_of_ne (mem_erase.mp hj).1]

def pair (p q : MvPolynomial σ K) : K :=
  ∑ a ∈ p.support, (mass a : K) * p.coeff a * q.coeff a

private theorem extend (p q : MvPolynomial σ K) {s : Finset (σ →₀ ℕ)} (hs : p.support ⊆ s) :
    pair p q = ∑ a ∈ s, (mass a : K) * p.coeff a * q.coeff a := by
  exact sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha,mul_zero,zero_mul]

theorem commute (p q : MvPolynomial σ K) : pair p q = pair q p := by
  classical
  rw [extend p q (show p.support ⊆ p.support ∪ q.support from subset_union_left),extend q p
    (show q.support ⊆ p.support ∪ q.support from subset_union_right)]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_add (p q s : MvPolynomial σ K) : pair p (q+s) = pair p q + pair p s := by
  simp only [pair,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,mul_add,sum_add_distrib]

theorem pair_smul (p q : MvPolynomial σ K) (c : K) : pair p (c • q) = c * pair p q := by
  simp only [pair,coeff_smul,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem pair_sum {ι : Type*} (p : MvPolynomial σ K) (s : Finset ι) (q : ι → MvPolynomial σ K) :
    pair p (∑ i ∈ s, q i) = ∑ i ∈ s, pair p (q i) := by
  simp only [pair,coeff_sum,mul_sum]
  exact sum_comm

theorem sum_pair {ι : Type*} (s : Finset ι) (q : ι → MvPolynomial σ K) (p : MvPolynomial σ K) :
    pair (∑ i ∈ s, q i) p = ∑ i ∈ s, pair (q i) p := by
  rw [commute,pair_sum]
  exact sum_congr rfl fun _ _ => commute _ _

theorem pair_basis (a : σ →₀ ℕ) (c : K) (q : MvPolynomial σ K) :
    pair (monomial a c) q = (mass a : K) * c * q.coeff a := by
  classical
  rw [extend _ _ (show (monomial a c).support ⊆ {a} from support_monomial_subset),sum_singleton,
    coeff_monomial,ite_eq_left rfl]

theorem adjoint (i : σ) (p q : MvPolynomial σ K) :
    pair (X i * p) q = pair p (pderiv i q) := by
  rw [as_sum p,mul_sum,sum_pair,sum_pair]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_comm,X,monomial_mul_monomial,pair_basis,pair_basis,coeff_pderiv,mass_add]
  push_cast
  ring

theorem positive {p : MvPolynomial σ ℚ} (hp : p ≠ 0) : 0 < pair p p := by
  have hm (a : σ →₀ ℕ) : 0 < (mass a : ℚ) := by
    exact_mod_cast (prod_pos (fun i _ => Nat.factorial_pos (a i)) : 0 < mass a)
  refine sum_pos (fun a ha => ?_) (support_nonempty.mpr hp)
  rw [mul_assoc,← sq]
  exact mul_pos (hm a) (sq_pos_of_ne_zero (mem_support_iff.mp ha))

variable {m r : ℕ}

def laplace (i j : Fin m) (p : Poly K m r) : Poly K m r :=
  ∑ k : Fin r, pderiv (Sum.inl (i,k)) (pderiv (Sum.inr (k,j)) p)

theorem gram_adjoint (i j : Fin m) (p q : Poly K m r) :
    pair (gram K r i j * p) q = pair p (laplace i j q) := by
  rw [gram,sum_mul,sum_pair,laplace,pair_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_comm (x K i k),mul_assoc,x,y,adjoint,adjoint]

end
end WeakRank.Fischer

#print axioms WeakRank.Fischer.gram_adjoint
#print axioms WeakRank.Fischer.positive
