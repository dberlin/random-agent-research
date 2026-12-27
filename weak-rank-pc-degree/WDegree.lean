module

public import WRank

@[expose] public section

/-! Top components of degree-bounded static certificates. The argument works
for an arbitrary constant matrix, without a rank or characteristic hypothesis. -/
namespace WeakRank.Drop
open MvPolynomial Finset
noncomputable section
variable {K : Type*} [Field K] {m r d : ℕ}

theorem gram_homogeneous (K : Type*) [Field K] (r : ℕ) (i j : Fin m) :
    (gram K r i j).IsHomogeneous 2 := by
  change gram K r i j ∈ homogeneousSubmodule _ _ 2
  exact Submodule.sum_mem _ fun k _ =>
    (isHomogeneous_X K (Sum.inl (i,k) : Var m r)).mul
      (isHomogeneous_X K (Sum.inr (k,j) : Var m r))

theorem gram_nonzero (K : Type*) [Field K] (hr : 1 ≤ r) (i j : Fin m) : gram K r i j ≠ 0 := by
  let z : Fin r := ⟨0, hr⟩
  let v : Var m r → K := Sum.elim (fun a => if a.2 = z then 1 else 0) (fun _ => 1)
  intro h
  have h' := congrArg (MvPolynomial.eval v) h
  simp [gram,x,y,v] at h'

theorem degree (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (i j : Fin m) :
    (eqn A r i j).totalDegree = 2 := by
  have h := (gram_homogeneous K r i j).totalDegree (gram_nonzero K hr i j)
  have h₁ := totalDegree_sub_C_le (gram K r i j) (A i j)
  have h₂ := totalDegree_add (eqn A r i j) (C (A i j))
  rw [show eqn A r i j + C (A i j) = gram K r i j by simp [eqn],totalDegree_C,h] at h₂
  unfold eqn at h₂ ⊢
  omega

theorem coefficient (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r) (a : Ix m)
    (q : Poly K m r) (h : (q * eqn A r a.1 a.2).totalDegree ≤ d + 2) : q.totalDegree ≤ d := by
  by_cases hz : q = 0
  · simp [hz]
  have he := degree A hr a.1 a.2
  have hn : eqn A r a.1 a.2 ≠ 0 := by intro h0; simp [h0] at he
  rw [totalDegree_mul_of_isDomain hz hn, he] at h
  omega

/-- A zero remainder needs explicit treatment at degree zero: `totalDegree 0 = 0`. -/
theorem remainder {q : Poly K m r} (hq : q.totalDegree ≤ d) :
    q - homogeneousComponent d q = 0 ∨ (q - homogeneousComponent d q).totalDegree < d := by
  by_cases hd : d = 0
  · subst d
    left
    exact sub_eq_zero.mpr (homogeneousComponent_eq_self
      (isHomogeneous_of_totalDegree_zero _ (Nat.eq_zero_of_le_zero hq))).symm
  right
  rw [totalDegree, Finset.sup_lt_iff (Nat.pos_of_ne_zero hd)]
  intro a ha
  rw [mem_support_iff,coeff_sub,coeff_homogeneousComponent] at ha
  by_contra! hn
  rcases hn.eq_or_lt with h | h
  · have he : Finsupp.degree a = d := h.symm
    rw [ite_eq_left he, sub_self] at ha
    exact ha rfl
  · have he := coeff_eq_zero_of_totalDegree_lt (hq.trans_lt h)
    simp [he] at ha

theorem project (A : Matrix (Fin m) (Fin m) K) (i j : Fin m) {q : Poly K m r}
    (hq : q.totalDegree ≤ d) :
    homogeneousComponent (d + 2) (q * eqn A r i j) = homogeneousComponent d q * gram K r i j := by
  have hg := gram_homogeneous K r i j
  have hm := (homogeneousComponent_isHomogeneous d q).mul hg
  have hl : homogeneousComponent (d + 2) ((q - homogeneousComponent d q) * gram K r i j) = 0 := by
    rcases remainder hq with hz | hs
    · simp [hz]
    apply homogeneousComponent_eq_zero
    refine (totalDegree_mul _ _).trans_lt (Nat.add_lt_add_of_lt_of_le hs ?_)
    by_cases h : gram K r i j = 0
    · simp [h]
    exact (hg.totalDegree h).le
  have hc : homogeneousComponent (d + 2) (q * C (A i j)) = 0 := by
    apply homogeneousComponent_eq_zero
    refine (totalDegree_mul _ _).trans_lt ?_
    rw [totalDegree_C]; omega
  rw [sub_mul, map_sub, homogeneousComponent_eq_self hm, sub_eq_zero] at hl
  rw [eqn,mul_sub,map_sub,hc,sub_zero,hl]

theorem top_relation (A : Matrix (Fin m) (Fin m) K) (hr : 1 ≤ r)
    (q : Ix m → Poly K m r) (hq : ∀ a, (q a * eqn A r a.1 a.2).totalDegree ≤ d + 2)
    (hp : (∑ a, q a * eqn A r a.1 a.2).totalDegree < d + 2) :
    ∑ a, homogeneousComponent d (q a) * gram K r a.1 a.2 = 0 := by
  rw [← homogeneousComponent_eq_zero _ _ hp, map_sum]
  exact sum_congr rfl fun a _ => (project A a.1 a.2 (coefficient A hr a _ (hq a))).symm

end
end WeakRank.Drop
