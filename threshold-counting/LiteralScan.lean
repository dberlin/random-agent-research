module

public import LiteralProduct
public import ClockTheorem3
public import ClockSupport

@[expose] public section
namespace ThresholdCounting.ProductPanel.Literal
open Finset Counted

variable {I U : Type} {A : I → Type} {d : ℕ}

/-- One entry per explicit row, including both signed rational payloads. The
scope and test delimiters are charged even when the respective lists are empty. -/
def tableSize (t : Table A d) :=
  t.coords.items.length + t.rows.length + (t.rows.map fun r => payload r.2).sum

def size (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
    (us : Roster U) (tests : U → Product A d) (ρ : ℚ) :=
  2 + scalarBits ρ + order.items.length +
    (order.items.map fun i => ((letters i).items.map fun a => 1 + scalarBits (w i a)).sum).sum +
    (us.items.map fun u => 1 + ((tests u).map fun t => 1 + tableSize t).sum).sum

def Table.clock (t : Table A d) (c : Coding A) (addr : ℕ) : CFactor A :=
  ⟨t.scope, fun x => let z := t.lookup c addr x; ⟨z.1,z.2⟩⟩

def clockTest (c : Coding A) (addr : ℕ) (l : Product A d) : CTest A :=
  l.map fun t => t.clock c addr

theorem clockTest_erase (c : Coding A) (addr : ℕ) (l : Product A d) :
    erase (clockTest c addr l) = convert c addr l := by
  rw [clockTest, erase, List.map_map]
  rfl

abbrev scanCost (N : ℕ) := 1 + N * (1 + N * (N + 4 * N + 2)) + N

private theorem Table.bounds (t : Table A d) (c : Coding A) {addr N : ℕ}
    (hc : ∀ i, c.width i ≤ N) (ha : addr ≤ N) (ht : tableSize t ≤ N) (x : Word A) :
    (t.lookup c addr x).2 ≤ scanCost N ∧
    scalarBits (t.lookup c addr x).1.1 + scalarBits (t.lookup c addr x).1.2 ≤ N := by
  unfold tableSize at ht
  constructor
  · have hk : keyWork c addr t.coords ≤ N * (N + 4 * N + 2) := by
      refine (List.sum_map_le_mul _ _ (c := N + 4 * N + 2) fun i _ => ?_).trans
        (Nat.mul_le_mul_right _ (by omega))
      have := hc i.val
      omega
    refine (t.lookup_spec c addr x).2.trans ?_
    unfold scanBudget scanCost
    gcongr <;> omega
  · rw [(t.lookup_spec c addr x).1]
    let k := restrictKey t.scope x
    have hm : (k,t.entry k) ∈ t.rows := List.mem_map.mpr ⟨k,t.keys.all k,rfl⟩
    have hp := List.mem_le_sum_map t.rows (fun r => payload r.2) hm
    change scalarBits (t.entry k).1 + scalarBits (t.entry k).2 ≤ N
    change (scalarBits (t.entry k).1 + 1) + (scalarBits (t.entry k).2 + 1) ≤ _ at hp
    omega

variable (w : ∀ i, A i → ℚ) (letters : ∀ i, Roster (A i)) (order : Order I)
  (us : Roster U) (tests : U → Product A d) (ρ : ℚ)

theorem input_bounds :
    let N := size w letters order us tests ρ
    2 ≤ N ∧ scalarBits ρ ≤ N ∧ order.items.length ≤ N ∧ us.items.length ≤ N ∧
      (∀ i, (letters i).items.length ≤ N) ∧ (∀ i a, scalarBits (w i a) ≤ N) := by
  intro N
  have hu := List.length_le_sum_map us.items
    (fun u => ((tests u).map fun t => 1 + tableSize t).sum)
  have hw (i : I) := List.mem_le_sum_map order.items
    (fun i => ((letters i).items.map fun a => 1 + scalarBits (w i a)).sum) (order.all i)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold N size; omega
  · unfold N size; omega
  · unfold N size; omega
  · unfold N size; omega
  · intro i
    have h := hw i
    have := List.length_le_sum_map (letters i).items (fun a => scalarBits (w i a))
    unfold N size; omega
  · intro i a
    have h := hw i
    have := List.mem_le_sum_map (letters i).items (fun a => 1 + scalarBits (w i a)) ((letters i).all a)
    unfold N size; omega

theorem clockTest_bdd [∀ i, DecidableEq (A i)] (u : U) :
    let N := size w letters order us tests ρ
    Bdd (clockTest (oneHot letters) order.items.length (tests u)) N (scanCost N) N := by
  intro N
  obtain ⟨-, -, ho, -, ha, -⟩ := input_bounds w letters order us tests ρ
  have hu := List.mem_le_sum_map us.items (fun u => 1 + ((tests u).map fun t => 1 + tableSize t).sum)
    (us.all u)
  have ht (t : Table A d) (h : t ∈ tests u) : tableSize t ≤ N := by
    have := List.mem_le_sum_map (tests u) (fun t => 1 + tableSize t) h
    unfold N size; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [clockTest, List.length_map]
    have := List.length_le_sum_map (tests u) tableSize
    unfold N size; omega
  · intro f hf x
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp hf
    exact (t.bounds (oneHot letters) ha ho (ht t h) x).1
  · intro f hf x
    obtain ⟨t,h,rfl⟩ := List.mem_map.mp hf
    exact (t.bounds (oneHot letters) ha ho (ht t h) x).2

#print axioms clockTest_erase
#print axioms input_bounds
#print axioms clockTest_bdd
end ThresholdCounting.ProductPanel.Literal
