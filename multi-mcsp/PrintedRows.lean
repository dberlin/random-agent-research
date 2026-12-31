module
public import PrintedMatrix
public import LiteralThreshold

@[expose] public section
noncomputable section
namespace Multi.Hard.Printed
open Classical Filter Multi.ParityEdges Multi.DepthLadder Multi.ReductionRows

/-- A row test only promises agreement on the actual matrices, not on
all Boolean matrices. Indices are literal offsets into the printer's word. -/
def AtCell (j i : ℕ) (f : List Bool → List Bool) (test : Cube (cells j) → Bool) : Prop :=
  ∀ x, test (fun k => (adjacency j x)[k.val]?.getD false) = (f (adjacency j x))[i]?.getD false

theorem AtCell.read {j i : ℕ} {f : List Bool → List Bool} {test : Cube (cells j) → Bool}
    (h : AtCell j i f test) (x : Cube (dyadic j).b) :
    test (matrix (dyadic j) (layout j) x) = (f (adjacency j x))[i]?.getD false := by
  rw [← h x]
  apply congrArg test
  funext k
  have hlen : k.val < (List.ofFn (matrix (dyadic j) (layout j) x)).length := by simp
  simp only [← layout_eq j x,List.getElem?_eq_getElem hlen,List.getElem_ofFn,Option.getD_some]

variable {u w p : ℕ → ℕ} {C d : ℕ} {f : List Bool → List Bool}

theorem adaptive_rows (small : Narrow C u)
    (rows : ∀ᶠ j in atTop, ∀ i : Fin (2^u j), ∃ test : Cube (cells j) → Bool,
      Literal.Computes (cells j) (p j) test ∧ AtCell j i.val f test) :
    Literals.Rows (tables u f) p := by
  filter_upwards [small,rows] with j h read
  intro g X
  obtain ⟨test,computes,matchBit⟩ := read (rowIndex h.1 (g,X))
  obtain ⟨tree,eq⟩ := (ReductionRows.restrict _ _ computes matchBit.read).tree
  refine ⟨tree,fun x => ?_⟩
  rw [eq]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  rfl

theorem depth_rows (small : Narrow C u)
    (rows : ∀ᶠ j in atTop, ∀ i : Fin (2^u j), ∃ test : Cube (cells j) → Bool,
      Gate (switches (cells j)) (w j) d (fun x => test x = true) ∧ AtCell j i.val f test) :
    DepthRows (tables u f) w d := by
  filter_upwards [small,rows] with j h read
  intro g X
  obtain ⟨test,gate,matchBit⟩ := read (rowIndex h.1 (g,X))
  have eq : (fun x => test (matrix (dyadic j) (layout j) x) = true) =
      fun x => tables u f j x g X := by
    funext x
    rw [matchBit.read x]
    rfl
  exact eq ▸ gate_matrix (layout j) gate

end Multi.Hard.Printed
