module

public import QueryCardinality

@[expose] public section
noncomputable section
namespace PartialComposition.Quantum
open Finset Comparison
open scoped Classical
variable {N : ℕ} {f : Promise (Cube (Fin N))}

lemma color_size {b : Bool} (h : 1/8192 ≤ ∑ x, if f x = some b then fair x else 0) :
    2^N ≤ 8192 * #{x | f x = some b} := by
  simp only [fair,← sum_filter,sum_const,nsmul_eq_mul] at h
  simp only [Cube,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at h
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by norm_num) (by positivity),one_mul,mul_comm] at h
  exact_mod_cast h

/-- Count the legal subset of the N-cube, not the weighted event rows. -/
theorem legal_size (mass : ∀ b, 1/8192 ≤ ∑ x, if f x = some b then fair x else 0) :
    2^N ≤ 4096 * #{x | f x ≠ none} := by
  have union : ({x | f x ≠ none} : Finset _) =
      (univ.filter fun x => f x = some true) ∪ (univ.filter fun x => f x = some false) := by
    ext x
    cases h : f x with
    | none => simp [h]
    | some b => cases b <;> simp [h]
  have disjoint : Disjoint (univ.filter fun x => f x = some true)
      (univ.filter fun x => f x = some false) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact Bool.false_ne_true (Option.some.inj ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hx).2))
  rw [union,card_union_of_disjoint disjoint]
  have a := color_size (mass true)
  have b := color_size (mass false)
  omega

/-- The random choice of the list is over before an algorithm is fixed.
    Each too-short computation has a particular legal input on which its
    success probability is strictly smaller than two thirds. -/
theorem worst_case (low : N ≤ 2^71 * queries f) {B : Type} [Fintype B] {t : ℕ}
    {ψ : State (Fin N) B} (run : Reach (Fin N) B t ψ) (out : Basis (Fin N) B → Bool)
    (short : 2^71 * t < N) :
    ∃ x b, f x = some b ∧ probability out (ψ x) b < 2/3 := by
  by_contra! all
  have correct : Computes f t := ⟨B,inferInstance,ψ,out,run,all⟩
  have h : queries f ≤ t := Nat.find_min' (exists_protocol f) correct
  exact short.not_ge (low.trans (Nat.mul_le_mul_left _ h))

end PartialComposition.Quantum
