module
public import CachedWiring
public import SequentialChoiceParamsSweep

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint
open BitTime SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (value value_cell)
variable {N r t i : ℕ}

/- The input column and output row numbers of each matrix are ordinary
   nonnegative integers. All divisors are powers of two. No runtime
   enumeration of a function space, Finset or arbitrary equivalence. -/

def rowKey (k j : ℕ) := (j/(k*2),j%(k*2)/2,j%(k*2)%2 == 1)

def lowEdge (k q j x : ℕ) : Bool :=
  let z := x%(k*q)
  decide ((x/(k*q),z/q,z%q/(q/2) == 1) = rowKey k j)

def patternEdge (k j x : ℕ) : Bool :=
  let y := rowKey k x
  decide ((j / 2^k, y.2.1, (j % 2^k).testBit y.2.1) = y)

def syndromeEdge (m k : ℕ) (columns : List ℕ) (j x : ℕ) : Bool :=
  let c := fun z : ℕ => columns[z]?.getD 0
  let s := applyColumns c k (x % 2^k)
  decide (s % 2^m = j % 2^m)

private theorem rowKey_eq (j : Fin (r*(groups N*2))) :
    let y := Wiring.rows N r j
    (y.1.val,y.2.1.val,y.2.2) = rowKey (groups N) j.val := by
  rw [rowKey]
  change (_,_,finTwoEquiv _) = _
  rw [(by decide : ∀ z : Fin 2, finTwoEquiv z = (z.val == 1))]
  rfl

theorem lowEdge_eq (j : Fin (r*(groups N*2))) (x : Fin (r*(groups N*alphabet t))) :
    lowEdge (groups N) (alphabet t) j.val x.val = Wiring.first N t r (Wiring.rows N r j) x := by
  let a := (flatten N t r).symm x
  let y := Wiring.rows N r j
  have half : (halves t a.2.2).1 = (a.2.2.val / (alphabet t / 2) == 1) := by
    change finTwoEquiv _ = _
    rw [(by decide : ∀ z : Fin 2, finTwoEquiv z = (z.val == 1))]
    change (a.2.2.val / (Fintype.card (Letter t) / 2) == 1) = _
    rw [show Fintype.card (Letter t) = alphabet t from Fintype.card_fin _]
  unfold lowEdge
  rw [← rowKey_eq j]
  change decide ((a.1.1.val,a.2.1.val,(a.2.2.val / (alphabet t / 2) == 1)) =
    (y.1.val,y.2.1.val,y.2.2)) = decide ((a.1.1,a.2.1,(halves t a.2.2).1) = y)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,half,Prod.ext_iff,Fin.ext_iff]

theorem patternEdge_eq (j : Fin (r*2^groups N)) (x : Fin (r*(groups N*2))) :
    patternEdge (groups N) j.val x.val = Wiring.middle (Wiring.patterns N r j) (Wiring.rows N r x) := by
  let y := Wiring.rows N r x
  let z : Fin r × Fin (2^groups N) := finProdFinEquiv.symm j
  unfold patternEdge
  rw [← rowKey_eq x]
  change decide ((z.1.val,y.2.1.val,z.2.val.testBit y.2.1.val) = (y.1.val,y.2.1.val,y.2.2)) =
    decide ((z.1,y.2.1,word (groups N) z.2 y.2.1) = y)
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,word_bit,Prod.ext_iff,Fin.ext_iff]

/-- Decode the chronological sign words. The terminator consumes one
    tape cell; the returned list contains the binary (complemented)
    columns. This pass does not seek, sort or rescore the columns. -/
def collect (m : ℕ) : Track → List Bool → List ℕ
  | [], _ => []
  | some b::xs, buf => collect m xs (b::buf)
  | none::xs, buf => (value buf.reverse ^^^ (2^m-1)) :: collect m xs []

private theorem collect_record (m : ℕ) (xs buf : List Bool) (rest : Track) :
    collect m (record xs ++ rest) buf =
      (value (buf.reverse ++ xs) ^^^ (2^m-1)) :: collect m rest [] := by
  induction xs generalizing buf with
  | nil => rw [List.append_nil]; rfl
  | cons b xs ih =>
    rw [show record (b::xs) = some b::record xs from rfl,List.cons_append,collect,ih,
      List.reverse_cons,List.append_assoc]; rfl

private theorem collect_row (m : ℕ) (xs : List (Fin (2^m))) :
    collect m (row m (xs.map Fin.val)) [] = xs.map (fun x => (join 0 x).val) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,show row m (x.val::xs.map Fin.val) =
      record (SequentialSweep.mask m x.val) ++ row m (xs.map Fin.val) from rfl,collect_record,ih,List.map_cons]
    have v : value (SequentialSweep.mask m x.val) = x.val := value_cell x.isLt
    simp only [List.reverse_nil,List.nil_append,v,join,Fin.val_zero,Nat.zero_xor]

def history (N : ℕ) := loopHistory (run (labels N) (groups N)).2

theorem collect_eq (N : ℕ) : collect (labels N) (history N) [] = (machineColumns N).toList.map Fin.val := by
  rw [history,loopHistory,collect_row,machineColumns_eq,← columns_eq]
  apply List.ext_getElem
  · simp
  · intro j _ _
    simp only [List.getElem_map,Vector.getElem_toList,columns,Vector.getElem_ofFn]

theorem syndromeEdge_eq (j : Fin i) (x : Fin (r*2^groups N)) :
    syndromeEdge (labels N) (groups N) (collect (labels N) (history N) []) j.val x.val =
      cachedLast (N:=N) (r:=r) (machineColumns N) j x := by
  let d := machineColumns N
  let c := fun z : ℕ => (d.toList.map Fin.val)[z]?.getD 0
  have h : ∀ z, z < groups N → c z = OrderedFiber.column (k:=labels N) (m:=groups N)
      (fun a : Group N => d[a.val]) z := by
    intro z hz
    have fit : z < (d.toList.map Fin.val).length := by simpa using hz
    simp only [c,List.getElem?_eq_getElem fit,List.getElem_map,Vector.getElem_toList,
      Option.getD_some,OrderedFiber.column,dite_eq_left hz]
  rw [collect_eq]
  apply Bool.eq_iff_iff.mpr
  simp only [syndromeEdge,cachedLast,cachedReader,decide_eq_true_eq,Fin.ext_iff,Fin.val_ofNat]
  exact iff_of_eq (congrArg (fun y => y % 2^labels N = j.val % 2^labels N)
    (applyColumns_congr h (x.val % 2^groups N)))

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
