module

public import WFischer

@[expose] public section

/-! Scalar transport for Fischer orthogonality. Instead of a Gram determinant,
extract rational coordinates using arbitrary rational-linear functionals. -/
namespace WeakRank.Fischer
noncomputable section
open MvPolynomial Finset
variable {K L : Type*} [Field K] [Field L] {σ : Type*} {m r : ℕ}

def substG (K : Type*) [Field K] (m r : ℕ) : MvPolynomial (Ix m) K →ₐ[K] Poly K m r :=
  aeval (fun a => gram K r a.1 a.2)

namespace Transport
variable (f : K →+ L)

def lift (p : MvPolynomial σ K) : MvPolynomial σ L := AddMonoidAlgebra.map f p

@[simp] theorem at_coeff (p : MvPolynomial σ K) (u : σ →₀ ℕ) :
    (lift f p).coeff u = f (p.coeff u) := rfl

theorem subset (p : MvPolynomial σ K) : (lift f p).support ⊆ p.support := by
  intro u hu
  by_contra h
  exact mem_support_iff.mp hu (by rw [at_coeff,notMem_support_iff.mp h,map_zero])

theorem degree (p : MvPolynomial σ K) : (lift f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_le fun _ hu => le_totalDegree (subset f p hu)

theorem const (a : K) : lift f (C a : MvPolynomial σ K) = C (f a) := by
  classical
  ext u
  simp only [at_coeff,coeff_C]
  split <;> simp

theorem addition (p q : MvPolynomial σ K) : lift f (p+q) = lift f p + lift f q := by
  ext u
  simp only [at_coeff,AddMonoidAlgebra.coeff_add,Finsupp.add_apply,map_add]

theorem shift (p : MvPolynomial σ K) (i : σ) : lift f (p * X i) = lift f p * X i := by
  classical
  ext u
  rw [at_coeff,coeff_mul_X',coeff_mul_X',at_coeff]
  split <;> simp

theorem sum {ι : Type*} (s : Finset ι) (p : ι → MvPolynomial σ K) :
    lift f (∑ i ∈ s, p i) = ∑ i ∈ s, lift f (p i) := by
  ext u
  simp only [at_coeff,coeff_sum,map_sum]

theorem subst (p : MvPolynomial (Ix m) K) (r : ℕ) :
    lift f (substG K m r p) = substG L m r (lift f p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [const,substG,substG,aeval_C,aeval_C]
    exact const f a
  | add p q hp hq => rw [map_add,addition,addition,map_add,hp,hq]
  | mul_X p a ih =>
    rw [map_mul,shift,map_mul,← ih]
    simp only [substG,aeval_X,gram,mul_sum,sum,x,y,← mul_assoc,shift]

variable [CharZero K]

theorem rational (l : K →ₗ[ℚ] ℚ) [Fintype σ] (q : MvPolynomial σ ℚ) (p : MvPolynomial σ K) :
    pair q (lift l.toAddMonoidHom p) =
      l (pair (lift (algebraMap ℚ K).toAddMonoidHom q) p) := by
  have h : (lift (algebraMap ℚ K).toAddMonoidHom q).support = q.support := by
    ext u
    rw [mem_support_iff,at_coeff,mem_support_iff]
    change algebraMap ℚ K (q.coeff u) ≠ 0 ↔ q.coeff u ≠ 0
    simp
  rw [pair,pair,h,map_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [at_coeff,at_coeff]
  change (mass u : ℚ) * q.coeff u * l (p.coeff u) =
    l ((mass u : K) * algebraMap ℚ K (q.coeff u) * p.coeff u)
  rw [← map_natCast (algebraMap ℚ K) (mass u),← map_mul,← Algebra.smul_def,map_smul,
    smul_eq_mul]

/-- Nondegeneracy on the subspace of Gram polynomials, with no injectivity
assumption on the substitution and no restriction on the degree cap. -/
theorem separates {d : ℕ} (P : MvPolynomial (Ix m) K) (hd : P.totalDegree ≤ d)
    (h : ∀ Q : MvPolynomial (Ix m) K, Q.totalDegree ≤ d →
      pair (substG K m r Q) (substG K m r P) = 0) : substG K m r P = 0 := by
  by_contra hn
  obtain ⟨u,hu⟩ := support_nonempty.mpr hn
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_ne_zero ℚ (mem_support_iff.mp hu)
  let Q := lift l.toAddMonoidHom P
  have hq : Q.totalDegree ≤ d := (degree _ _).trans hd
  have ht := h (lift (algebraMap ℚ K).toAddMonoidHom Q) ((degree _ _).trans hq)
  rw [← subst] at ht
  have he := rational l (substG ℚ m r Q) (substG K m r P)
  rw [ht,map_zero,subst] at he
  refine (positive (p := substG ℚ m r Q) ?_).ne he.symm
  intro hz
  unfold Q at hz
  rw [← subst] at hz
  apply hl
  change (lift l.toAddMonoidHom (substG K m r P)).coeff u = 0
  simp [hz]

end Transport
end
end WeakRank.Fischer

#print axioms WeakRank.Fischer.Transport.separates
