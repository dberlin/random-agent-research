module

public import PrismWriterDictionary
import all ReferenceSelector

@[expose] public section
noncomputable section
namespace Multi.PrismWriter
open Finset Classical Prism OrderReversal Exec Lookup Reference

attribute [local instance high] Reference.tableEq

/-- Uniform over all promised input graphs and all column orders. The machine
prints the adjacency matrix, not a circuit or a chosen order of its columns. -/
theorem uniform_writer :
    ∃ w : Writer, TM.Prints (TM.emitted w) ∧
      (∀ d : Instance, TM.emitted w (graphBits d.E) = graphBits (constructed d)) ∧
      ∀ z : ℕ, ∃ n₀ : ℕ, ∀ d : Instance, n₀ ≤ d.n →
        let F := constructed d
        let T := targets (code d.size) (aux d.size) F
        let m := base F
        let r := 17 * (3102 * unitCost (Nat.log 2 d.n))
        (z+4)*r ≤ d.n ∧ Graph F ∧ Connected F ∧ (∀ v, #{e ∈ F | v ∈ e} = 3) ∧
        F.card = d.E.card + 12*d.a ∧ T.card = m ∧
        (∀ s, Fits T s ↔ m + 5*d.a + coverPrice d.E d.simple ≤ s) ∧
        (∀ b, Fits T (m + 5*d.a + b) ↔ ∃ C, Cover d.E C ∧ C.card ≤ b) ∧
        (∃ L : Fin m ≃ T, List.ofFn (fun i => (L i).val) = reference d (DictionaryOrder.words d.size) ∧
          Fits {address (binaryTag m) (fun i => (L i).val)} (3*d.n/2+r)) ∧
        (∀ L : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L i).val)} (m+3*d.n/2+r)) ∧
        (∀ b, d.n ≤ 2*b → m+3*d.n/2+r+(d.n/4-r) ≤ m+5*d.a+b) := by
  obtain ⟨w,hw,emit⟩ := graph_writer
  refine ⟨w,hw,emit,?_⟩
  intro z
  obtain ⟨K,hK⟩ := uniform_error (17*(z+4))
  refine ⟨2^K,?_⟩
  intro d hd F T m r
  have lo := Nat.pow_log_le_self 2 d.pos.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d.n
  have large : K ≤ Nat.log 2 d.n := by
    by_contra! h
    exact (hi.trans_le ((Nat.pow_le_pow_right (by decide) h).trans hd)).false
  obtain ⟨hk,hj,small⟩ := hK _ large
  have cap : (z+4)*r ≤ d.n := calc
    _ = 17*(z+4)*(3102*unitCost (Nat.log 2 d.n)) := by unfold r; ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans (small.trans lo)
  have u : 0 < unitCost (Nat.log 2 d.n) := by
    have hd' : 0 < Nat.log 2 d.n := by omega
    exact lt_of_lt_of_le (by positivity) (smallCost hk hj)
  obtain ⟨simple,conn,cubic,card,count,joint,test⟩ := constructed_spec d
  obtain ⟨L,order,price,all⟩ := DictionaryOrder.writer d hk hj lo hi
  refine ⟨cap,simple,conn,cubic,card,count,joint,test,⟨L,order,?_⟩,?_,?_⟩
  · obtain ⟨p,hp,np,ap⟩ := price
    exact ⟨p,hp,by unfold r; omega,ap⟩
  · intro L'
    obtain ⟨p,hp,np,ap⟩ := all L'
    refine ⟨p,hp,?_,ap⟩
    unfold m F r
    omega
  · intro b hb
    have le : 4*r ≤ d.n := (Nat.mul_le_mul_right r (Nat.le_add_left _ _)).trans cap
    unfold Instance.a
    omega

#print axioms uniform_writer
end Multi.PrismWriter
end
