module
public import ParityLocal
import all PadLayer
import all ParityExtend

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open Finset LocalRead Signal RecoveryBound
open scoped Classical
noncomputable section

private theorem bitMask_column {N : ℕ} (U : Finset (Fin (labels N))) (j : Group N) :
    (bitMask U).val (column N j) =
      ∏ i ∈ U, sgn (greedyColumns (Equiv.refl _) (groups N) j i) := by
  apply prod_congr rfl
  intro i _
  have bit (x : Label N) : -sgn (x.val.testBit i.val) = sgn (signs (labels N) x i) := by
    rw [← word_bit]
    change _ = sgn (!(word (labels N) x i))
    cases word (labels N) x i <;> simp [sgn]
  unfold column
  rw [bit]
  simp [reader, readBits, parity_sign]

/-- Add only high padding bits to the target, preserving its value on every node. -/
theorem padded_mask {N : ℕ} (large : 16 ≤ depth N) (l : List ℕ) (fit : Fits N l)
    (chain : l.IsChain (fun t u => 2*u+1 ≤ 3*t)) :
    ∃ g : Mask (labels N), readsAll N l g ∧ (active N g).card ≤ RecoveryBound.fan N := by
  obtain ⟨le,cap⟩ := RecoveryBound.room large
  have zero (b : Bool) (s a i : ℕ) (hi : labels N - bits N ≤ i) :
      (node N l (point N l) b s a).testBit i = false := by
    apply Nat.testBit_lt_two_pow
    exact (((node_lt l (point N l) b s a).trans_le (input_bound large fit chain)).trans_le cap).trans_le
      (Nat.pow_le_pow_right (by decide) hi)
  have hi : ¬ labels N - bits N ≤ target l := by
    intro h
    have bad := zero true 0 0 _ h
    rw [node_bit] at bad
    contradiction
  let e : Fin (bits N) ↪ Fin (labels N) :=
    ⟨fun j => ⟨labels N-bits N + j.val, by omega⟩, fun x y h => Fin.ext
      (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let P := univ.map e
  have top (j : Fin (labels N)) (hj : j ∈ P) : labels N-bits N ≤ j.val := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hj
    exact Nat.le_add_right _ _
  let u : Fin (labels N) := ⟨target l, by omega⟩
  have out : u ∉ P := fun h => hi (top _ h)
  obtain ⟨hk,hk',_⟩ := group_bound large
  have small : 4*groups N/11+1 < 2^P.card := by
    rw [show P.card = bits N by simp [P]]
    change _ < groups N
    omega
  obtain ⟨v,hv,count⟩ := light (greedyColumns (Equiv.refl _) (groups N)) P u out small
    (RecoveryBound.distance hk (by omega))
  refine ⟨bitMask (insert u v), ?_, ?_⟩
  · intro b s a
    simp only [bitMask, prod_insert (show u ∉ v from fun h => out (hv h))]
    rw [prod_eq_one (fun i h => by rw [zero b s a _ (top _ (hv h))]; simp [sgn]), mul_one]
    change -sgn ((node N l (point N l) b s a).testBit (target l)) = _
    rw [node_bit]
    cases b <;> simp [sgn]
  · rw [Fintype.card_fin] at count
    simp only [active, bitMask_column]
    exact Nat.le_sub_of_add_le count

#check padded_mask
#print axioms padded_mask
end
end PartialComposition.Secret.Linear.ParityPrice
