module
public import PadAverage
public import PadRead
public import PadDistance
public import BitLayout
public import LinearRecover

@[expose] public section
namespace PartialComposition.Secret.Linear.RecoveryBound
open Finset LocalRead
variable {N t : ℕ} {l : List ℕ}

def fan (N : ℕ) := groups N - (4 * groups N / 11 + 1)

private theorem room (large : 16 ≤ depth N) :
    bits N ≤ labels N ∧ N^6 ≤ 2^(labels N-bits N) := by
  have big := base_size large
  have g : 2^bits N ≤ N :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have m : bits N ≤ labels N := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (g.trans ((Nat.le_self_pow (by decide : 8 ≠ 0) N).trans (label_bound N)))
  refine ⟨m, Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 2^bits N)⟩
  rw [← pow_add, Nat.sub_add_cancel m]
  exact (Nat.mul_le_mul_left (N^6) (g.trans (Nat.le_self_pow (by decide : 2 ≠ 0) N))).trans
    (by rw [← pow_add]; exact label_bound N)

/-- The same selected children recover the requested parent bit at every
    occurrence. The other bits used in the parity are all padding. -/
theorem layer (large : 16 ≤ depth N) (i : ℕ) :
    ∃ J : Finset (Group N), J.card ≤ fan N ∧ ∀ a b : Group N → Bool,
      (reader N a).val < N^6 → (reader N b).val < N^6 →
      (∀ j ∈ J, a j = b j) → (reader N a).val.testBit i = (reader N b).val.testBit i := by
  obtain ⟨le,cap⟩ := room large
  have zero (s : Label N) (h : s.val < N^6) (j : ℕ) (hj : labels N-bits N ≤ j) :
      s.val.testBit j = false :=
    Nat.testBit_lt_two_pow ((h.trans_le cap).trans_le (Nat.pow_le_pow_right (by decide) hj))
  by_cases hi : labels N-bits N ≤ i
  · exact ⟨∅, Nat.zero_le _, fun a b ha hb _ => (zero _ ha _ hi).trans (zero _ hb _ hi).symm⟩
  let e : Fin (bits N) ↪ Fin (labels N) :=
    ⟨fun j => ⟨labels N-bits N + j.val, by omega⟩, fun x y h => Fin.ext
      (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let P := univ.map e
  have top (j : Fin (labels N)) (hj : j ∈ P) : labels N-bits N ≤ j.val := by
    obtain ⟨a,_,rfl⟩ := mem_map.mp hj
    exact Nat.le_add_right _ _
  let u : Fin (labels N) := ⟨i,by omega⟩
  have out : u ∉ P := fun h => hi (top _ h)
  obtain ⟨hk,hk',_⟩ := group_bound large
  have small : 4*groups N/11+1 < 2^P.card := by
    rw [show P.card = bits N by simp [P]]
    change _ < groups N
    omega
  obtain ⟨v,hv,count⟩ := light (greedyColumns (Equiv.refl _) (groups N)) P u out small
    (distance hk (by omega))
  rw [Fintype.card_fin] at count
  refine ⟨univ.filter (fun j : Group N =>
    (∏ a ∈ insert u v, sgn (greedyColumns (Equiv.refl _) (groups N) j a)) = -1),
    Nat.le_sub_of_add_le count, ?_⟩
  intro a b ha hb agree
  apply read_one u v a b (fun h => out (hv h)) (fun j hj => agree j (mem_filter.mpr ⟨mem_univ _,hj⟩))
  intro j hj
  exact (zero _ ha _ (top _ (hv hj))).trans (zero _ hb _ (top _ (hv hj))).symm

/-- Each occurrence contributes its pattern bit at a fixed bit offset. -/
theorem child (v : Valid N) (c : Choices N (t :: l)) (p : Place N l) (j : Group N) :
    (keyAt v (t :: l) c (p,j)).testBit (2*t+23) =
      halfBit v j (keyAt v l c.1 p) (c.2 p).2.1.val := by
  have h := assemble_eq v j (keyAt v l c.1 p) (c.2 p)
  refine (congrArg (fun x : ℕ => x.testBit (2*t+23)) h.symm).trans ?_
  simp only [assemble, finish_bit, lt_self_iff_false, ite_false, ite_true]

#check layer
#print axioms layer
#check child
#print axioms child
end PartialComposition.Secret.Linear.RecoveryBound
