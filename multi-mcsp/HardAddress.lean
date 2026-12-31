module

public import PermuteSelector
public import Mathlib.Data.Nat.Bits

@[expose] public section
noncomputable section
namespace Multi.Hard
open Finset Classical

/-- The first variable is the guard. Bit i of the data mask has weight 2^(i+1). -/
def scalarBits (u : ℕ) (f : Table (Fin (u-1))) : List Bool :=
  (List.range (2^u)).map fun i => decide (f (i.testBit 0)
    (univ.filter fun j => i.testBit (j.val+1) = true))

@[simp] theorem scalarBits_length (u : ℕ) (f : Table (Fin (u-1))) :
    (scalarBits u f).length = 2^u := by simp [scalarBits]

def rank : List Bool → ℕ
  | [] => 0
  | b :: w => Nat.bit b (rank w)

theorem rank_lt (w : List Bool) : rank w < 2^w.length := by
  induction w with
  | nil => simp [rank]
  | cons b w ih =>
    rw [rank,Nat.bit_val,List.length_cons,pow_succ]
    have := Bool.toNat_le b
    omega

theorem test_rank (w : List Bool) (i : ℕ) : (rank w).testBit i = w[i]?.getD false := by
  induction w generalizing i with
  | nil => simp [rank]
  | cons b w ih =>
    cases i with
    | zero => exact Nat.testBit_bit_zero b (rank w)
    | succ i => exact (Nat.testBit_bit_succ i b (rank w)).trans (ih i)

/-- The addressed bit is defined even for empty or malformed responses. -/
def address (w bits : List Bool) : Bool := bits[rank w % bits.length]?.getD false

def inputRow (m : ℕ) (b : Bool) (X : Finset (Fin (m-1))) :=
  b :: List.ofFn fun i => decide (i ∈ X)

theorem inputRow_length {m : ℕ} (hm : 1 ≤ m) (b : Bool) (X : Finset (Fin (m-1))) :
    (inputRow m b X).length = m := by simp [inputRow,Nat.sub_add_cancel hm]

def tableAt (L : List Bool → Bool) (m : ℕ) : Table (Fin (m-1)) :=
  fun b X => L (inputRow m b X) = true

/-- All dummy wires are identified with the guard, not fixed to constants.
    Constants would not be free in this circuit model. -/
def padded (m u : ℕ) (b : Bool) (X : Finset (Fin (u-1))) :=
  univ.filter fun i : Fin (m-1) => if h : i.val < u-1 then (⟨i.val,h⟩ : Fin (u-1)) ∈ X else b = true

private theorem pad_wire (m u : ℕ) (i : Fin (m-1)) :
    Free (fun b X => i ∈ padded m u b X) := by
  by_cases h : i.val < u-1
  · right
    refine ⟨⟨i.val,h⟩,?_⟩
    funext b X
    simp [padded,h,mono]
  · left
    funext b X
    simp [padded,h,guard]

theorem address_at {m u : ℕ} (hu : 1 ≤ u) (le : u ≤ m) (b : Bool) (X : Finset (Fin (u-1)))
    (f : Table (Fin (u-1))) :
    address (inputRow m b (padded m u b X)) (scalarBits u f) = true ↔ f b X := by
  let w := inputRow m b (padded m u b X)
  let i := rank w % 2^u
  have hi : i < 2^u := Nat.mod_lt _ (by positivity)
  have zero : i.testBit 0 = b := by
    rw [Nat.testBit_mod_two_pow,decide_eq_true (show 0 < u from hu),Bool.true_and,test_rank]
    rfl
  have row : (univ.filter fun j : Fin (u-1) => i.testBit (j.val+1) = true) = X := by
    ext j
    have hj : j.val < m-1 := by omega
    have lt : j.val+1 < u := by omega
    rw [mem_filter, Nat.testBit_mod_two_pow, decide_eq_true lt, Bool.true_and, test_rank]
    simp [w,inputRow,hj,padded,j.isLt]
  rw [address,scalarBits_length]
  change (scalarBits u f)[i]?.getD false = true ↔ _
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp only [scalarBits,List.getElem_map,List.getElem_range,Option.getD_some,zero,row,decide_eq_true_eq]

/-- Gate prices do not increase on passing from m inputs to the addressed u
    inputs. The scalar transducer is used only at this one length. -/
theorem restrict_cost {m u s : ℕ} (hu : 1 ≤ u) (le : u ≤ m) (L : List Bool → Bool)
    (f : Table (Fin (u-1)))
    (reads : ∀ w : List Bool, w.length = m → L w = address w (scalarBits u f))
    (small : Fits {tableAt L m} s) : Fits {f} s := by
  have same : (fun b X => tableAt L m b (padded m u b X)) = f := by
    funext b X
    unfold tableAt
    rw [reads _ (inputRow_length (hu.trans le) _ _)]
    exact propext (address_at hu le b X f)
  obtain ⟨l,hl,size,wire,_⟩ := Lookup.substitute (padded m u) Program.nil
    (fun i => Or.inl (pad_wire m u i)) small
  rw [same] at wire
  refine ⟨l,hl,by simpa using size,fun g hg => ?_⟩
  rw [mem_singleton.mp hg]
  exact wire

end Multi.Hard
