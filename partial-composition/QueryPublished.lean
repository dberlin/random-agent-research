module

public import QueryBinary

@[expose] public section
namespace PartialComposition.Quantum
open Finset Comparison Samples
open scoped Classical

/-- Logarithmic-width query separation. Each occurrence is a signed
    conjunction on k different coordinates. The width, common binary
    check matrix and two sets of labels are fixed before the algorithm;
    only the failing legal input may depend on the algorithm. -/
theorem signed_query_list (N : ℕ) (size : 2^128 ≤ N) :
    let s := Nat.log 2 N
    let k := 1024*s
    let M := (2^s)^5
    ∃ (r : ℕ) (D : BinaryList N k M r), 128*r ≤ k ∧ 2^r = 4096*M ∧ Distance D.H ∧
      D.clauses.length = 2*M*2^(k-r) ∧ D.clauses.length ≤ N^1030 ∧
      (∀ x b, D.promise x = some b ↔ sole D.clauses x b) ∧
      (∀ b, 2^N ≤ 8192 * #{x | D.promise x = some b}) ∧
      2^N ≤ 4096 * #{x | D.promise x ≠ none} ∧
      N ≤ 2^71 * queries D.promise ∧ Computes D.promise N ∧
      (bdeg D.promise)^2 ≤ 75497472*N*s ∧
      ∀ (B : Type) [Fintype B] (t : ℕ) (ψ : State (Fin N) B) (out : Basis (Fin N) B → Bool),
        Reach (Fin N) B t ψ → 2^71*t < N →
        ∃ x b, sole D.clauses x b ∧ probability out (ψ x) b < 2/3 := by
  intro s k M
  let n := 2^s
  have hs : 128 ≤ s := Nat.le_log_of_pow_le (by decide) size
  have lo : n ≤ N := Nat.pow_log_le_self _ (by omega)
  have hi : N < 2*n := by
    simpa only [n,s,pow_succ'] using Nat.lt_pow_succ_log_self (b:=2) (by decide) N
  have two : 2 ≤ n := (pow_one (2:ℕ)).symm.le.trans
    (Nat.pow_le_pow_right (by decide) (show 1 ≤ s by omega))
  let p := Scale.choice size hs (show n = 2^s by rfl) lo hi
  obtain ⟨D,dist,_,_,mass,price,cheap⟩ := BinaryList.choose p
  have len := D.length dist (by have := p.distance; omega) (by have := p.fit; omega)
  have low := Scale.lower size price
  refine ⟨p.r,D,p.fit,p.alphabet,dist,len,?_,D.legal,fun b => color_size (mass b),
    legal_size mass,low,?_,(Nat.pow_le_pow_left cheap 2).trans (Scale.grade hs rfl lo hi),?_⟩
  · rw [len]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.sub_le _ _))).trans (Scale.list_size rfl lo two)
  · simpa only [Fintype.card_fin] using query_upper D.promise
  intro B inst t ψ out run short
  obtain ⟨x,b,legal,miss⟩ := worst_case low run out short
  exact ⟨x,b,(D.legal x b).mp legal,miss⟩

end PartialComposition.Quantum
