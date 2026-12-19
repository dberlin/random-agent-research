module

public import Printer
public import GreedyRun
public import CheckRun

/- `SignedRepair.Run` pairs a value with an independent natural number. The
   operation counts below include the assigned `Machine.matrixWork` allowance;
   their polynomial bounds do not certify execution times. The source machine's
   acceptance clock is separate from these annotations. -/

@[expose] public section
namespace Multi
noncomputable section
open Finset Printer
open scoped Classical
open SignedRepair (Machine Word Run Poly)

structure Instance (D : Type) where
  out : List (Bits D)
  budget : ℕ

variable {s a n : ℕ}

/-- Compute the code once. Both the dictionary and the output loop read the
    same materialized masks. The last summand charges the serialized instance. -/
def compile (g : SignedRepair.Graph n) (k : ℕ) : Run (Instance (CodeBit n)) :=
  let edges := graphRun g
  let labels := GreedyRun.run n
  let dict := dictRun labels.value
  let table := printRun labels.value dict.value edges.value
  let b := dict.value.card + edges.value.card + k
  ⟨⟨table.value,b⟩, edges.cost + labels.cost + dict.cost + table.cost + inputSize table.value b⟩

theorem compile_value (g : SignedRepair.Graph n) (k : ℕ) :
    (compile g k).value = ⟨columns (conflicts g), base (conflicts g) + k⟩ := by
  simp only [compile, graph_value, GreedyRun.run_value, dict_value, print_value, columns, base, aux]

/-- A single polynomial for the graph stage. The arguments after `v` are
    the width, cube size and number of outputs, respectively. -/
def allowance (v b r m : ℕ) :=
  v*v*6 + 100*(v+1)^3*((2*v)^20+1)*(128*(v+1)+1)^2 +
  r * (1 + maskCost v b) + printCost m b r + (b + (m+v) + 3 + m + m*r)

def graphBound (v : ℕ) := allowance v (128*(v+1)) (2*(2*v)^128) (512*v + v*v)

private theorem allowance_le {b r m : ℕ} (hb : b ≤ 128*(n+1))
    (hr : r ≤ 2*(2*n)^128) (hm : m ≤ 512*n + n*n) :
    allowance n b r m ≤ graphBound n := by
  unfold graphBound allowance printCost sortCost maskCost
  gcongr

theorem compile_cost (g : SignedRepair.Graph n) (k : ℕ) (hn : 2 ≤ n) (hk : k ≤ n) :
    (compile g k).cost ≤ graphBound n := by
  let L := GreedyRun.run n
  let E := graphRun g
  let A := dictRun L.value
  have hg : Graph E.value := by rw [show E.value = conflicts g from graph_value g]; exact conflicts_graph _
  have he : E.value.card ≤ n*n := by rw [show E.value = conflicts g from graph_value g]; exact conflicts_size _
  have ha : A.value.card ≤ 512*n := by
    simp only [A,L,dict_value,GreedyRun.run_value]
    exact (aux_spec hn).2
  have ht : (printRun L.value A.value E.value).value.length = A.value.card + E.value.card := by
    rw [print_value, emit_length]
  have hb : Fintype.card (CodeBit n) ≤ 128*(n+1) := by
    rw [card_codeBit]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_le_self _ _) _)
  refine le_trans ?_ (allowance_le hb (code_rows_le hn) (Nat.add_le_add ha he))
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (graph_cost g) (GreedyRun.run_cost hn))
      (dict_cost L.value)) (print_cost L.value A.value hg)
  · change inputSize (printRun L.value A.value E.value).value (A.value.card + E.value.card + k) ≤ _
    unfold inputSize rows
    rw [ht]
    gcongr

/-- Materialize the local compatibility tests of the fixed machine, then
    print the graph reduction. No accepting run is supplied to this map. -/
def reduce (M : Machine s a) (d : ℕ) (w : Word n) : Run (Instance (CodeBit (order s a d n))) :=
  let g := Machine.indexed (M.matrix w (SignedRepair.clock d n))
  let t := compile g (order s a d n - need d n)
  ⟨t.value, Machine.matrixWork d (order s a d n) + t.cost⟩

/-- Common upper bound on the serialized instance size and the assigned count. -/
def reductionCountBound (s a d n : ℕ) :=
  Machine.matrixWork d (order s a d n) + graphBound (order s a d n)

theorem reductionCountBound_poly (s a d : ℕ) : Poly (reductionCountBound s a d) := by
  have v := order_poly s a d
  have p := v.add (.const 1)
  have b := (Poly.const 128).mul p
  have r := (Poly.const 2).mul (((Poly.const 2).mul v).pow 128)
  have m := ((Poly.const 512).mul v).add (v.mul v)
  have matrix := (Poly.const (d+32)).add ((Poly.const 256).mul (v.pow 2))
  have greedy := (((Poly.const 100).mul (p.pow 3)).mul
    ((((Poly.const 2).mul v).pow 20).add (.const 1))).mul ((b.add (.const 1)).pow 2)
  have j := (Poly.const 3).mul b
  have hit := (v.mul ((Poly.const 1).add (j.add (.const 1)))).add j
  have mask : Poly (fun i => maskCost (order s a d i) (128*(order s a d i + 1))) :=
    ((((Poly.const 256).mul ((Poly.const 1).add (hit.add (.const 3)))).add
      (v.mul ((Poly.const 1).add b))).add b).add (.const 4)
  have sort := ((m.add (.const 1)).pow 2).mul ((b.add (.const 1)).pow 2)
  have col := (r.mul ((Poly.const 1).add (b.add (.const 3)))).add ((Poly.const 2).mul b)
  have printer := sort.add (m.mul ((Poly.const 1).add col))
  have size := (((b.add (m.add v)).add (.const 3)).add m).add (m.mul r)
  exact matrix.add ((((((v.mul v).mul (.const 6)).add greedy).add
    (r.mul ((Poly.const 1).add mask))).add printer).add size)

private theorem at_budget {G : Finset (Finset (Fin n))} (hn : 2 ≤ n) (hg : Graph G) (k : ℕ) :
    (∃ C, Cover G C ∧ C.card ≤ k) ↔ realizes (columns G) (base G + k) := by
  obtain ⟨_, _, _, _, _, _, hcost⟩ := vertex_cover hn hg
  rw [hcost]
  simp only [Nat.add_le_add_iff_left]

theorem reduces (M : Machine s a) (d : ℕ) (w : Word n) :
    let t := reduce M d w
    inputSize t.value.out t.value.budget ≤ reductionCountBound s a d n ∧
    inputSize t.value.out t.value.budget ≤ t.cost ∧ t.cost ≤ reductionCountBound s a d n ∧
    t.value.out ≠ [] ∧ t.value.out.Nodup ∧ (∀ u ∈ t.value.out, Positive u) ∧
    (M.Accepts w (SignedRepair.clock d n) ↔ realizes t.value.out t.value.budget) := by
  have hv := (order_bounds s a d n).1.trans (order_bounds s a d n).2
  have hg : Graph (graphOf M d w) := conflicts_graph _
  obtain ⟨ne, nd, hp, _⟩ := vertex_cover hv hg
  intro t
  have sz : inputSize t.value.out t.value.budget ≤ t.cost :=
    (Nat.le_add_left ..).trans (Nat.le_add_left ..)
  have count : t.cost ≤ reductionCountBound s a d n :=
    Nat.add_le_add_left (compile_cost _ _ hv (Nat.sub_le ..)) _
  refine ⟨sz.trans count, sz, count, ?_⟩
  simp only [t,reduce,Machine.indexed_eq,compile_value]
  exact ⟨ne, nd, hp, (machine_cover M d w).symm.trans (at_budget hv hg _)⟩

/-- Verifier correctness, witness bit length and a polynomial bound on the
    assigned operation count. The gate budget is unary in `inputSize`. -/
def VerifierSpec : Prop :=
  Poly verifyBudget ∧ ∀ (D : Type) [Fintype D] (out : List (Bits D)) (budget : ℕ), out ≠ [] →
    let z := inputSize out budget
    (realizes out budget ↔ ∃ l : List (Bits D), l.length ≤ budget ∧
        (verifyRun out budget l).value = true) ∧
    ∀ l : List (Bits D), l.length ≤ budget → l.length * rows D ≤ z^2 ∧
      (verifyRun out budget l).cost ≤ verifyBudget z

/-- One map per source language, preserving membership and producing distinct
    positive conjunctions. The polynomial bounds both the full unary-budget
    instance size and the assigned operation count. -/
def ReductionSpec : Prop :=
  ∀ L : SignedRepair.Language, SignedRepair.NP L → ∃ s a d : ℕ, ∃ M : Machine s a,
    Poly (reductionCountBound s a d) ∧ ∀ n (w : Word n),
      let t := reduce M d w
      inputSize t.value.out t.value.budget ≤ reductionCountBound s a d n ∧
      inputSize t.value.out t.value.budget ≤ t.cost ∧ t.cost ≤ reductionCountBound s a d n ∧
      t.value.out ≠ [] ∧ t.value.out.Nodup ∧ (∀ u ∈ t.value.out, Positive u) ∧
      (L n w ↔ realizes t.value.out t.value.budget)

/-- Correctness of the verifier and reduction, polynomial witness and output
    sizes, and polynomial bounds on hand-assigned counts, not machine steps. -/
theorem multi_mcsp_spec : VerifierSpec ∧ ReductionSpec := by
  constructor
  · refine ⟨verifyBudget_poly, ?_⟩
    intro D _ out b ne z
    constructor
    · simp only [verifyRun_value]; exact verify_iff out b
    · intro l hl
      have hr : rows D ≤ out.length * rows D := Nat.le_mul_of_pos_left _ (List.length_pos_iff.mpr ne)
      refine ⟨?_,verifyRun_cost out b l ne hl⟩
      rw [sq]
      exact Nat.mul_le_mul (by unfold z inputSize; omega) (by unfold z inputSize; omega)
  · rintro L ⟨s,a,d,M,hM⟩
    refine ⟨s,a,d,M,reductionCountBound_poly s a d,fun n w => ?_⟩
    obtain ⟨size, sz, count, ne, nd, hp, ok⟩ := reduces M d w
    exact ⟨size, sz, count, ne, nd, hp, (hM n w).trans ok⟩

#print axioms vertex_cover
#print axioms transfer_gap
#print axioms multi_mcsp_spec

end
end Multi
