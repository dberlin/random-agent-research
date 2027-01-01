module

public import PromiseCodeOrbit

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical
namespace Majority

variable {I : Type} [Fintype I] {p : Cube I → ℝ} {d : ℕ}

private def Lift (d : ℕ) (p : Cube I → ℝ) := ∀ S : Finset I,
  ∃ P : ℝ[X], P.natDegree ≤ d+S.card ∧ ∀ x,
    P.eval (weight x) = orbit (fun y => p y * mono S y) x

private lemma lift_deg (hp : Deg (ordinary I).coord d p) : Lift d p := by
  apply hp.by_var Lift
  · intro a S
    obtain ⟨P,deg,e⟩ := mono_poly S
    refine ⟨C a * P,(natDegree_C_mul_le _ _).trans (by omega),?_⟩
    intro x
    rw [eval_mul,eval_C,e]
    unfold orbit
    rw [mul_sum]
  · intro d f g hf hg S
    obtain ⟨P,u,p⟩ := hf S
    obtain ⟨Q,v,q⟩ := hg S
    refine ⟨P+Q,(natDegree_add_le P Q).trans (max_le u v),?_⟩
    intro x
    simp only [eval_add,p,q,orbit,add_mul,sum_add_distrib]
  · intro d f hf i S
    obtain ⟨P,u,p⟩ := hf (insert i S)
    obtain ⟨Q,v,q⟩ := hf S
    have h : (C 2 * P).natDegree ≤ d+1+S.card := by
      apply (natDegree_C_mul_le _ _).trans
      have := card_insert_le i S
      omega
    refine ⟨C 2 * P - Q,(natDegree_sub_le _ _).trans (max_le h (by omega)),?_⟩
    intro x
    rw [eval_sub,eval_mul,eval_C,p,q]
    unfold orbit
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro σ _
    change 2 * (f (x ∘ σ) * mono (insert i S) (x ∘ σ)) - f (x ∘ σ) * mono S (x ∘ σ) =
      f (x ∘ σ) * bit i (x ∘ σ) * mono S (x ∘ σ)
    rw [mono_add,bit01]
    ring
  · intro a b f ih le S
    obtain ⟨P,h,e⟩ := ih S
    exact ⟨P,h.trans (by omega),e⟩

def MajorityFit (p : Cube I → ℝ) := ∀ x, (1 ≤ weight x → |p x - 1| ≤ 1/2) ∧
  (weight x ≤ -1 → |p x - (-1)| ≤ 1/2)

/-- A polynomial on the cube need not itself be symmetric. Its average over
permutations is an honest polynomial of the centered Hamming weight. -/
theorem layers (hp : Deg (ordinary I).coord d p) (fit : MajorityFit p) :
    ∃ P : ℝ[X], P.natDegree ≤ d ∧ ∀ x : Cube I, (1 ≤ weight x → |P.eval (weight x) - 1| ≤ 1/2) ∧
      (weight x ≤ -1 → |P.eval (weight x) - (-1)| ≤ 1/2) := by
  obtain ⟨P,deg,e⟩ := lift_deg hp ∅
  simp only [mono,prod_empty,mul_one,card_empty,add_zero] at deg e
  let n := (Fintype.card (Equiv.Perm I):ℝ)
  have np : 0 < n := by unfold n; positivity
  refine ⟨P * C (n⁻¹),(natDegree_mul_C_le _ _).trans deg,fun x => ?_⟩
  rw [eval_mul,eval_C,e,← div_eq_mul_inv]
  have avg (b : ℝ) (h : ∀ σ : Equiv.Perm I, |p (x ∘ σ)-b| ≤ 1/2) :
      |orbit p x/n-b| ≤ 1/2 := by
    have t : orbit p x/n-b = (∑ σ : Equiv.Perm I, (p (x ∘ σ)-b))/n := by
      rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]
      change orbit p x/n-b = (orbit p x-n*b)/n
      rw [sub_div,mul_div_cancel_left₀ _ np.ne']
    rw [t,abs_div,abs_of_pos np,div_le_iff₀ np]
    apply (abs_sum_le_sum_abs ..).trans
    apply (sum_le_sum (s:=univ) (fun σ _ => h σ)).trans
    simp [n,mul_comm]
  exact ⟨fun h => avg _ (fun σ => (fit _).1 (by rw [permute]; exact h)),
    fun h => avg _ (fun σ => (fit _).2 (by rw [permute]; exact h))⟩

lemma realize {N j : ℕ} (hj : j ≤ N) :
    ∃ x : Cube (Fin (2*N)), weight x = j ∧ ∃ y : Cube (Fin (2*N)), weight y = -(j:ℝ) := by
  have v (a : ℕ) (ha : a ≤ 2*N) :
      weight (fun i : Fin (2*N) => decide (i.val < a)) = (a:ℝ)-N := by
    unfold weight bit
    rw [sum_first _ _ ha]
    push_cast
    ring
  refine ⟨_,(v (N+j) (by omega)).trans (by push_cast; ring),_,
    (v (N-j) (by omega)).trans (by rw [Nat.cast_sub hj]; ring)⟩

end Majority

end PartialComposition.Unbounded.PromiseCode
