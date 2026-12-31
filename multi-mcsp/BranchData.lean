module

public import CoverWriter

@[expose] public section
noncomputable section
namespace Multi.UnorderedGap.Branch
open CoverScan Exec Classical Finset

/-- Snapshot before a choice, including all previously accepted gates in
    this layer. `contains` is proof-side only; neither supports, fanout
    counts nor the candidate status bits occur in the tape. -/
structure Prefix where
  size : ℕ
  atoms : ℕ
  cap : ℕ
  lay : ℕ
  parent : Fin size → Fin size → Prop
  level : Fin size → ℕ
  bounded : ∀ j, level j ≤ lay
  contains : Fin size → Fin atoms → Prop
  expand : ∀ i a, contains i a ↔ i.val = a.val ∨
    ∃ j : Fin size, j.val < i.val ∧ parent i j ∧ contains j a

namespace Prefix
variable (z : Prefix)

/-- Reuse the five-field row-major matrix reader. The first matrix is
    direct parent incidence. The second is unary layer number. The two
    reserved rectangles are zero-filled, and are fully charged. -/
def data : MatrixInput :=
  ⟨z.size,z.cap,z.size,z.atoms,z.lay,z.parent,fun i j => j.val < z.level i,
    fun _ _ => False,fun _ _ => False⟩

def tape := z.data.tape

def env (z : Prefix) := MatrixInput.input z.data

def children (i : Fin z.size) := (univ.filter fun j => z.parent j i).card

def meets (i j : Fin z.size) := ∃ a, z.contains i a ∧ z.contains j a

def allowed (i j : Fin z.size) :=
  z.level i = z.lay - 1 ∧ (z.level j ≤ z.lay - 2) ∧
  z.children i < z.cap ∧ z.children j < z.cap ∧
  ∀ w, ¬ (z.meets w i ∧ z.meets w j)

/-- A one authorizes either operation. Zeros are explicit rejections;
    the rectangular output includes wrong-layer and saturated pairs. -/
def menu := block z.allowed

lemma menu_length : z.menu.length = z.size*z.size := block_length _

lemma menu_bit (i j : Fin z.size) : bitAt z.menu (j.val + z.size*i.val) = 1 ↔ z.allowed i j := by
  simpa only [List.nil_append,List.append_nil,List.length_nil,Nat.zero_add,menu] using
    read_block z.allowed i j [] []

lemma tape_length : z.tape.length = z.size+z.cap+z.size+z.atoms+z.lay+5 +
    z.size*z.size + z.size*z.lay + z.cap*z.lay + z.atoms*z.lay := z.data.tape_length

end Prefix
end Multi.UnorderedGap.Branch
