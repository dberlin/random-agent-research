module
public import DepthEntries
public import HardConsequence

@[expose] public section
noncomputable section
namespace Multi.Hard.Printed
open Classical Filter Multi.ParityEdges Multi.TwistedLadder Multi.ReductionRows Multi.TM

abbrev cells (j : ℕ) := (dyadic j).n * (dyadic j).n

theorem size_pos (j : ℕ) : 0 < (dyadic j).n := by rw [dyadic_size]; positivity

def layout (j : ℕ) (i : Fin (cells j)) : Vertex (dyadic j) × Vertex (dyadic j) :=
  ((labels j).symm ⟨i.val / (dyadic j).n,(Nat.div_lt_iff_lt_mul (size_pos j)).mpr i.isLt⟩,
   (labels j).symm ⟨i.val % (dyadic j).n,Nat.mod_lt _ (size_pos j)⟩)

/-- The exact n² input bits consumed by the single transducer are the
labelled adjacency predicates, without an advice-dependent permutation. -/
theorem layout_eq (j : ℕ) (x : Cube (dyadic j).b) :
    List.ofFn (matrix (dyadic j) (layout j) x) = adjacency j x := by
  have len : (adjacency j x).length = cells j := by simp [adjacency,cells]
  apply List.ext_getElem (by rw [List.length_ofFn,len])
  intro i _ hi
  let k : Fin (cells j) := ⟨i,hi.trans_eq len⟩
  have atCell := matrix_exact x (layout j k).1 (layout j k).2
  have index : (labels j (layout j k).1).val * (dyadic j).n +
      (labels j (layout j k).2).val = i := by
    simp only [layout,Equiv.apply_symm_apply,k]
    rw [Nat.mul_comm,Nat.div_add_mod]
  rw [index,List.getElem?_eq_getElem hi,Option.getD_some] at atCell
  rw [List.getElem_ofFn]
  change decide (Multi.DepthLadder.edges (dyadic j) (layout j k) x) = _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  exact atCell.symm

def decode (u : ℕ) (bits : List Bool) : Table (Fin (u-1)) := fun g X =>
  bits[rank (inputRow u g X)]?.getD false = true

/-- Every bit of a correctly sized word is accounted for, not just the
entries used in the proof of hardness. -/
theorem encode_decode {u : ℕ} (hu : 1 ≤ u) (bits : List Bool) (len : bits.length = 2^u) :
    scalarBits u (decode u bits) = bits := by
  apply List.ext_getElem (by rw [scalarBits_length,len])
  intro i hi hj
  obtain ⟨⟨g,X⟩,eq⟩ := (rows hu).surjective ⟨i,hj.trans_eq len⟩
  have left := table_exact hu (decode u bits) g X
  change _ ↔ bits[(rows hu (g,X)).val]?.getD false = true at left
  rw [eq,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] at left
  exact Bool.eq_iff_iff.mpr left

def tables (u : ℕ → ℕ) (f : List Bool → List Bool) : Tables u := fun j x =>
  decode (u j) (f (adjacency j x))

variable {u : ℕ → ℕ} {C : ℕ} {f : List Bool → List Bool}

theorem printed (small : Narrow C u)
    (length : ∀ᶠ j in atTop, ∀ x, (f (adjacency j x)).length = 2^(u j)) :
    ∀ᶠ j in atTop, ∀ x, f (adjacency j x) = scalarBits (u j) (tables u f j x) := by
  filter_upwards [small,length] with j bound len
  exact fun x => (encode_decode bound.1 _ (len x)).symm

end Multi.Hard.Printed
