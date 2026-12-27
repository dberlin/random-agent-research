module

public import RankSpecialize
public import Mathlib.Algebra.MvPolynomial.PDeriv

@[expose] public section
noncomputable section
namespace PartitionRank
open Classical Finset GraphWitness

variable {I X E F σ : Type*} [Field F] {l r : E → I} {n : ℕ}

/-- `B j k` is the coefficient of parameter `k` in the moving side. The
coefficient identity is over F, before choosing a parameter or extension. -/
def Fixed (l r : E → I) (T : σ → (I → X) → F) (n : ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (S : J → Set I) (A : J → (I → X) → F)
      (B : J → σ → (I → X) → F),
    Fintype.card J ≤ n ∧ (∀ j, (S j).Nonempty ∧ (S j)ᶜ.Nonempty ∧
      On (S j) (A j) ∧ ∀ k, On (S j)ᶜ (B j k)) ∧
    ∀ x, Valid l r x → ∀ k, T k x = ∑ j, A j x * B j k x

section Differential
open MvPolynomial

private def diff (a : σ → F) (d p : MvPolynomial σ F) (k : σ) : F :=
  (eval a d * eval a (pderiv k p) - eval a (pderiv k d) * eval a p) / (eval a d)^2

private theorem diff_mul (a : σ → F) (d p q : MvPolynomial σ F) (k : σ) (hd : eval a d ≠ 0) :
    diff a d (p*q) k = eval a p * diff a d q k + eval a q * (eval a (pderiv k p) / eval a d) := by
  simp only [diff,pderiv_mul,map_add,map_mul]
  field_simp
  ring

private theorem diff_cancel (a : σ → F) (d p : MvPolynomial σ F) (k : σ) (hd : eval a d ≠ 0) :
    diff a d (d*p) k = eval a (pderiv k p) := by
  simp only [diff,pderiv_mul,map_add,map_mul]
  field_simp
  ring

private theorem diff_sum {J : Type} [Fintype J] (a : σ → F) (d : MvPolynomial σ F)
    (P : J → MvPolynomial σ F) (k : σ) : diff a d (∑ j, P j) k = ∑ j, diff a d (P j) k := by
  simp only [diff,map_sum,mul_sum,← sum_sub_distrib,div_eq_mul_inv,← sum_mul]

variable [Fintype σ]

def pencil (T : σ → (I → X) → F) (x : I → X) : MvPolynomial σ F :=
  ∑ k, C (T k x) * MvPolynomial.X k

private theorem pencil_diff (T : σ → (I → X) → F) (x : I → X) (k : σ) :
    pderiv k (pencil T x) = C (T k x) := by
  rw [pencil,map_sum,sum_eq_single k]
  · rw [pderiv_C_mul,pderiv_X_self,mul_one]
  · intro j _ hj; rw [pderiv_C_mul,pderiv_X_of_ne hj,mul_zero]
  · exact fun h => (h (mem_univ _)).elim

/-- One rational completion yields fixed factors with loss two in every
characteristic. In particular, this does not posit a rational parametrization
of pointwise choices of decompositions. -/
theorem fixed_of_generic_completion [Finite I] [Finite X] [Infinite F]
    (T : σ → (I → X) → F)
    (h : Completes l r (fun x => algebraMap (MvPolynomial σ F) (RatFamily σ F)
      (pencil T x)) n) : Fixed l r T (2*n) := by
  obtain ⟨d,Q,hd,hq,eq⟩ := clearCompletion (pencil T) h
  obtain ⟨a,ha⟩ := regularPoint hd
  obtain ⟨J,instJ,S,A,B,hJ,hS,e⟩ := hq
  let L := Sum.elim S (fun j => (S j)ᶜ)
  let U := Sum.elim (fun j x => eval a (A j x)) (fun j x => eval a (B j x))
  let V := Sum.elim (fun j k x => diff a d (B j x) k)
    (fun j k x => eval a (pderiv k (A j x)) / eval a d)
  refine ⟨J ⊕ J,inferInstance,L,U,V,?_,?_,?_⟩
  · rw [Fintype.card_sum,two_mul]; exact Nat.add_le_add hJ hJ
  · rintro (j|j)
    · obtain ⟨hl,hr,hf,hg⟩ := hS j
      refine ⟨hl,hr,fun x y he => congrArg (eval a) (hf x y he),?_⟩
      intro k x y he
      exact congrArg (fun p => diff a d p k) (hg x y he)
    · obtain ⟨hl,hr,hf,hg⟩ := hS j
      simp only [L,Sum.elim_inr,compl_compl]
      refine ⟨hr,hl,fun x y he => congrArg (eval a) (hg x y he),?_⟩
      intro k x y he
      exact congrArg (fun p => eval a (pderiv k p) / eval a d) (hf x y he)
  · intro x hx k
    calc
      T k x = eval a (pderiv k (pencil T x)) := by rw [pencil_diff,eval_C]
      _ = diff a d (Q x) k := by rw [eq x hx,diff_cancel _ _ _ _ ha]
      _ = _ := by
        rw [e,diff_sum,Fintype.sum_sum_type]
        simp only [diff_mul _ _ _ _ _ ha, sum_add_distrib,U,V,Sum.elim_inl,Sum.elim_inr]

end Differential

/-- A single choice of both coefficient lists works for *every* ring embedding
and all directions. The parameter weights occur only on the moving side. -/
theorem Fixed.all_extensions [Fintype σ] {T : σ → (I → X) → F} (h : Fixed l r T n) :
    ∃ (J : Type) (_ : Fintype J) (S : J → Set I) (A : J → (I → X) → F)
      (B : J → σ → (I → X) → F),
    Fintype.card J ≤ n ∧ (∀ j, (S j).Nonempty ∧ (S j)ᶜ.Nonempty ∧
      On (S j) (A j) ∧ ∀ k, On (S j)ᶜ (B j k)) ∧
    ∀ (K : Type*) [Field K] (φ : F →+* K) (w : σ → K) x, Valid l r x →
      ∑ k, w k * φ (T k x) = ∑ j, φ (A j x) * ∑ k, w k * φ (B j k x) := by
  obtain ⟨J,instJ,S,A,B,hJ,hS,e⟩ := h
  refine ⟨J,instJ,S,A,B,hJ,hS,?_⟩
  intro K _ φ w x hx
  simp only [e x hx,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  ring

end PartitionRank
end
