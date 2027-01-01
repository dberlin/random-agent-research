module

public import SliceGap

@[expose] public section
noncomputable section
namespace PartialComposition.Unbounded.PromiseCode
open Finset Polynomial
open scoped Classical
namespace Majority

variable {I : Type} [Fintype I]

def weight (x : Cube I) := (∑ i, bit i x) / 2

def bit01 (x : Cube I) (i : I) := (1+bit i x)/2

def mono (S : Finset I) (x : Cube I) := ∏ i ∈ S, bit01 x i

def orbit (p : Cube I → ℝ) (x : Cube I) := ∑ e : Equiv.Perm I, p (x ∘ e)

lemma permute (x : Cube I) (e : Equiv.Perm I) : weight (x ∘ e) = weight x := by
  exact congrArg (fun y : ℝ => y/2) (Equiv.sum_comp e (fun i => sgn (x i)))

omit [Fintype I] in
lemma mono_add (S : Finset I) (x : Cube I) (i : I) :
    mono (insert i S) x = bit01 x i * mono S x := by
  by_cases h : i ∈ S
  · rw [insert_eq_of_mem h]
    unfold mono
    rw [← mul_prod_erase S (bit01 x) h,← mul_assoc]
    have e : bit01 x i * bit01 x i = bit01 x i := by
      unfold bit01 bit
      cases x i <;> norm_num [sgn]
    rw [e]
  unfold mono
  rw [prod_insert h]

private lemma exchange {S : Finset I} {i j : I} (hi : i ∉ S) (hj : j ∉ S) (x : Cube I) :
    orbit (mono (insert i S)) x = orbit (mono (insert j S)) x := by
  let e := Equiv.swap i j
  unfold orbit
  rw [← Equiv.sum_comp (Equiv.mulRight e) (fun σ : Equiv.Perm I => mono (insert i S) (x ∘ σ))]
  apply sum_congr rfl
  intro σ _
  change mono (insert i S) (x ∘ (σ * e)) = _
  rw [mono_add,mono_add]
  have a : bit01 (x ∘ (σ * e)) i = bit01 (x ∘ σ) j := by simp [bit01,bit,e]
  rw [a]
  apply congrArg (fun y : ℝ => bit01 (x ∘ σ) j * y)
  apply prod_congr rfl
  intro k hk
  have h : e k = k := Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem hk hi)
    (ne_of_mem_of_not_mem hk hj)
  change (1 + sgn (x (σ (e k)))) / 2 = _
  rw [h]
  rfl

lemma recurrence {S : Finset I} {i : I} (hi : i ∉ S) (x : Cube I) :
    ((Fintype.card I:ℝ) - S.card) * orbit (mono (insert i S)) x =
      (weight x + Fintype.card I / 2 - S.card) * orbit (mono S) x := by
  let A := fun j => orbit (mono (insert j S)) x
  have total : ∑ j, A j = (weight x + Fintype.card I / 2) * orbit (mono S) x := by
    unfold A orbit
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro e _
    simp_rw [mono_add]
    rw [← sum_mul]
    have z : ∑ j, bit01 (x ∘ e) j = weight x + Fintype.card I / 2 := by
      unfold bit01
      rw [← sum_div,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one,
        ← permute x e]
      unfold weight
      ring
    rw [z]
  have used : ∑ j ∈ S, A j = (S.card:ℝ) * orbit (mono S) x := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun j hj => by simp [A,insert_eq_of_mem hj]
  have fresh : ∑ j ∈ Sᶜ, A j = ((Fintype.card I:ℝ) - S.card) * orbit (mono (insert i S)) x := by
    have equal : ∑ j ∈ Sᶜ, A j = ∑ _j ∈ Sᶜ, A i :=
      sum_congr rfl fun j hj => exchange (mem_compl.mp hj) hi x
    rw [equal,sum_const,card_compl,nsmul_eq_mul,Nat.cast_sub (card_le_univ S)]
  rw [← sum_add_sum_compl S A] at total
  rw [← fresh,sub_mul,← used,← total]
  ring

theorem mono_poly (S : Finset I) : ∃ P : ℝ[X], P.natDegree ≤ S.card ∧
    ∀ x, P.eval (weight x) = orbit (mono S) x := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨C (Fintype.card (Equiv.Perm I) : ℝ), by simp, fun x => by simp [orbit,mono]⟩
  | @insert i S hi ih =>
    obtain ⟨P,hp,eval⟩ := ih
    let b := (Fintype.card I : ℝ) - S.card
    have pos : 0 < b := sub_pos.mpr (Nat.cast_lt.mpr (by
      have := card_le_univ (insert i S)
      rw [card_insert_of_notMem hi] at this
      exact this))
    let t := (Fintype.card I:ℝ)/2-S.card
    refine ⟨(P*(X+C t))*C (b⁻¹),?_,fun x => ?_⟩
    · rw [card_insert_of_notMem hi]
      apply (natDegree_mul_C_le _ _).trans
      exact natDegree_mul_le_of_le hp (natDegree_X_add_C t).le
    rw [eval_mul,eval_mul,eval_add,eval_X,eval_C,eval_C,eval,← div_eq_mul_inv,div_eq_iff pos.ne']
    unfold t b
    linarith only [recurrence hi x]

end Majority

end PartialComposition.Unbounded.PromiseCode
