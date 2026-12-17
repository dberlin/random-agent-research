module
public import FacetGraphs
public import FacetVerifier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
namespace CorrelationFacets
open Finset Matrix

/-- Total preprocessing, including zero clauses and the empty clause.
    With one clause the occurrence list is nonempty exactly in the yes case. -/
def yesCNF : CNF := ⟨2,2,id,id,fun _ => true⟩
def noCNF : CNF := ⟨2,0,Fin.elim0,id,fun _ => true⟩
def pad (F : CNF) := if 2 ≤ F.m then F else if F.m = 0 ∨ 0 < F.n then yesCNF else noCNF

theorem pad_ok (F : CNF) : Sat (pad F) ↔ Sat F := by
  unfold pad; split
  · rfl
  · rename_i hm; split
    · rename_i h
      have hy : Sat yesCNF := ⟨fun _ => true, fun i => ⟨i,rfl,rfl⟩⟩
      refine iff_of_true hy ?_
      rcases h with h|h
      · exact ⟨fun _ => true,fun i => False.elim (by have := i.isLt; omega)⟩
      · let x : Fin F.n := ⟨0,h⟩
        exact ⟨fun _ => F.sign x,fun i => ⟨x,Fin.ext (by omega),rfl⟩⟩
    · rename_i h
      apply iff_of_false
      · rintro ⟨_,ha⟩
        obtain ⟨x,_⟩ := ha (0 : Fin 2)
        exact Fin.elim0 x
      · rintro ⟨_,ha⟩
        obtain ⟨x,_⟩ := ha ⟨0,by omega⟩
        have := x.isLt
        omega

theorem pad_size (F : CNF) : 2 ≤ (pad F).m ∧ (pad F).m + (pad F).n ≤ F.m + F.n + 4 := by
  unfold pad; split_ifs <;> simp [yesCNF,noCNF]
  omega

/-- The explicit enumeration fixes every tie of the greedy algorithm. -/
structure OrderList (X : Type) [Fintype X] where
  data : List X
  mem : ∀ i, i ∈ data
  size : data.length = Fintype.card X

def finList (n : ℕ) : OrderList (Fin n) := ⟨List.finRange n,by simp,by simp⟩

def OrderList.plus {X Y : Type} [Fintype X] [Fintype Y] (a : OrderList X) (b : OrderList Y) :
    OrderList (X ⊕ Y) where
  data := a.data.map Sum.inl ++ b.data.map Sum.inr
  mem := by rintro (i|j) <;> simp [a.mem,b.mem]
  size := by simp [a.size,b.size,Fintype.card_sum]

def occurrenceList (F : CNF) : OrderList (Nodes F) := (finList F.n).plus (finList (F.m-1))

def vertexList (F G : CNF) : OrderList (InputGraph F G) :=
  (((occurrenceList F).plus (occurrenceList F)).plus (occurrenceList G)).plus (finList 1)

def blocks (F G : CNF) : Helpers (sourceGraph F G) (InputGraph F G × InputGraph F G) :=
  greedy _ (.inr 0) (by
    rintro (x|i)
    · rfl
    · have hi : i = 0 := Subsingleton.elim _ _
      subst i; exact (sourceGraph F G).loop _) (vertexList F G).data (vertexList F G).mem

-- The output type contains three copies of the nested finite sum for
-- the joined graph, exceeding Lean's default instance-tree size.
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 900000

abbrev GraphIndex (F G : CNF) := InputGraph (pad F) (pad G)
abbrev Output (F G : CNF) := Bit (GraphIndex F G) (GraphIndex F G × GraphIndex F G)

abbrev bitEquality (V : Type) [DecidableEq V] : DecidableEq (Bit V (V × V)) :=
  inferInstance

instance outputEq (F G : CNF) : DecidableEq (Output F G) := bitEquality (GraphIndex F G)

def threshold (F G : CNF) := target (pad F) (pad G)

def raw (F G : CNF) : Form (Output F G) ℤ := normal (blocks (pad F) (pad G)) (threshold F G)

def reduce (t : Geometry) (F G : CNF) : Binary (Output F G) :=
  match t with
  | .correlation => integral (raw F G)
  | .cut => integral (toCut (raw F G))

/-- Counts explicit clause slots and occurrence records, a lower bound
    on the bit length of the source (including the two record headers). -/
def records (F G : CNF) := F.m + F.n + G.m + G.n + 2

theorem threshold_bound (F G : CNF) : 2 ≤ threshold F G ∧ threshold F G ≤ 2 * (records F G : ℤ) + 12 := by
  obtain ⟨hf,hf'⟩ := pad_size F
  obtain ⟨hg,hg'⟩ := pad_size G
  unfold threshold target records; omega

theorem reduction_iff (t : Geometry) (F G : CNF) :
    Recognize t (reduce t F G) ↔ Sat F ∧ ¬ Sat G := by
  have e : Facet cor (raw F G) ↔ Sat F ∧ ¬ Sat G := by
    refine (facet_iff (blocks (pad F) (pad G)) (threshold_bound F G).1).trans ?_
    rw [threshold,source_exact _ _ (pad_size F).1 (pad_size G).1,pad_ok,pad_ok]
  cases t with
  | correlation => simpa only [Recognize,reduce,Geometry.row,clear_integral] using e
  | cut => simpa only [Recognize,reduce,Geometry.row,clear_integral,cut_facet_iff] using e

theorem coefficient_restriction (F G : CNF) : 2 ≤ threshold F G ∧
    ∀ i, (reduce .correlation F G).den i = 1 ∧ Six (threshold F G) ((reduce .correlation F G).num i) :=
  ⟨(threshold_bound F G).1,fun i => ⟨rfl, normal_six _ _ i⟩⟩

/-- Polynomial bounds, deliberately unexpanded to show the successive
    vertex, bit and explicit coefficient table dimensions. -/
def nodesBudget (n : ℕ) := 2 * n + 16
def bitsBudget (n : ℕ) := 2 + (nodesBudget n + nodesBudget n * nodesBudget n)
def coeffBudget (n : ℕ) := (bitsBudget n + 1)^2 + 1

theorem nodes_bound (F G : CNF) : Fintype.card (GraphIndex F G) ≤ nodesBudget (records F G) := by
  have hf := pad_size F
  have hg := pad_size G
  simp only [GraphIndex,InputGraph,Nodes,Fintype.card_sum,Fintype.card_fin,nodesBudget,records]
  omega

theorem bit_bound (F G : CNF) : Fintype.card (Output F G) ≤ bitsBudget (records F G) := by
  have aux (V : Type) [Fintype V] {n : ℕ} (h : Fintype.card V ≤ nodesBudget n) :
      Fintype.card (Bit V (V × V)) ≤ bitsBudget n := by
    simp only [Bit,Item,Fintype.card_sum,Fintype.card_bool,Fintype.card_prod,bitsBudget]
    exact Nat.add_le_add_left (Nat.add_le_add h (Nat.mul_le_mul h h)) _
  exact aux _ (nodes_bound F G)

theorem output_bound (F G : CNF) : dim (Output F G) ≤ coeffBudget (records F G) := by
  unfold coeffBudget
  exact (dim_bound _).trans (Nat.add_le_add_right
    (Nat.pow_le_pow_left (Nat.add_le_add_right (bit_bound F G) _) _) _)

/-- All prefixes of the dense change-of-coordinate products stay small. -/
theorem change_bound {X : Type} [DecidableEq X] (i j : Col X) :
    |(changeCoords 2 1 : Matrix (Col X) (Col X) ℤ) i j| ≤ 2 := by
  cases j with
  | none =>
    change |(Pi.single none 2 : Form X ℤ) i| ≤ 2
    rw [Pi.single_apply]; split <;> decide
  | some e =>
    induction e using Sym2.ind with
    | _ x y =>
      change |transCol 2 1 x y i| ≤ 2
      simp only [transCol,Pi.single_apply,Pi.sub_apply,Pi.add_apply,ite_apply]
      split_ifs <;> decide

theorem raw_bound (F G : CNF) (i : Col (Output F G)) : |raw F G i| ≤ threshold F G := by
  have h : Six (threshold F G) (raw F G i) := (coefficient_restriction F G).2 i |>.2
  have hk := (threshold_bound F G).1
  rw [abs_le]; unfold Six at h; omega

theorem cut_prefix (F G : CNF) (i : Col (Output F G)) (s : Finset (Col (Output F G))) :
    |∑ j ∈ s, changeCoords 2 1 i j * raw F G j| ≤ (dim (Output F G) : ℤ) * (2 * threshold F G) := by
  apply (abs_sum_le_sum_abs _ _).trans
  have hp (j : Col (Output F G)) (_ : j ∈ s) :
      |changeCoords 2 1 i j * raw F G j| ≤ 2 * threshold F G := by
    rw [abs_mul]; exact mul_le_mul (change_bound i j) (raw_bound F G j) (abs_nonneg _) (by decide)
  refine (sum_le_card_nsmul _ _ _ hp).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ s)
    (by have := (threshold_bound F G).1; omega)

def wordBudget (n : ℕ) := (coeffBudget n + 1) * (4 * n + 24)

theorem output_width (t : Geometry) (F G : CNF) : InputFits (wordBudget (records F G)) (reduce t F G) := by
  intro i
  have hk := threshold_bound F G
  have hd := output_bound F G
  have hb : (dim (Output F G) : ℤ) * (2 * threshold F G) ≤ wordBudget (records F G) := by
    unfold wordBudget; push_cast
    exact mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have hn : threshold F G ≤ wordBudget (records F G) := by
    have hpos : 1 ≤ dim (Output F G) := by rw [dim,Fintype.card_option]; omega
    nlinarith
  constructor
  · have hu : |(reduce t F G).num i| ≤ (wordBudget (records F G) : ℤ) := by
      cases t
      · exact (raw_bound _ _ i).trans hn
      · exact (cut_prefix F G i univ).trans hb
    rw [← Int.natCast_natAbs] at hu
    have hu' : ((reduce t F G).num i).natAbs ≤ wordBudget (records F G) := by exact_mod_cast hu
    exact Nat.le_trans hu' Nat.lt_two_pow_self.le
  · cases t <;> exact Fits.bit _ (Or.inr rfl)

/-- Tabulated ordered-pair blocks. Each iteration charges the current
    membership scan and a vertex visit, plus one seed adjacency probe. -/
def blockWork {V : Type} [Fintype V] [DecidableEq V] (g : Graph V) (L : OrderList V) :=
  ∑ p : V × V, (1 + L.data.length + (scan g L.data (seed g p)).2)

theorem block_work_bound {V : Type} [Fintype V] [DecidableEq V] (g : Graph V) (L : OrderList V)
    {n : ℕ} (h : Fintype.card V ≤ n) : blockWork g L ≤ n*n * (1+n+n*n) := by
  have hp (p : V × V) (_ : p ∈ univ) : 1 + L.data.length + (scan g L.data (seed g p)).2 ≤ 1+n+n*n := by
    have hs := (scan_spec g L.data _ (seed_ind g p)).2.2.2
    rw [L.size] at hs ⊢
    exact Nat.add_le_add (Nat.add_le_add_left h _) (hs.trans (Nat.mul_le_mul h h))
  refine (sum_le_card_nsmul _ _ _ hp).trans ?_
  simp only [card_univ,smul_eq_mul,Fintype.card_prod]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h h)

/-- Explicit loop count in the indexed word model: preprocessing, pair
    adjacency table, greedy blocks, one normal-entry lookup per column,
    and for CUT a multiply and add for every entry of the dense substitution. -/
def reductionWork (t : Geometry) (F G : CNF) :=
  records F G + (Fintype.card (GraphIndex F G))^2 +
    blockWork (sourceGraph (pad F) (pad G)) (vertexList (pad F) (pad G)) +
    dim (Output F G) + match t with
      | .correlation => 0
      | .cut => 2 * dim (Output F G) ^ 2

def timeBudget (n : ℕ) := n + (nodesBudget n)^2 +
  nodesBudget n * nodesBudget n * (1 + nodesBudget n + nodesBudget n * nodesBudget n) +
  coeffBudget n + 2 * coeffBudget n ^ 2

theorem reduction_work (t : Geometry) (F G : CNF) : reductionWork t F G ≤ timeBudget (records F G) := by
  have hv := nodes_bound F G
  have hd := output_bound F G
  unfold reductionWork timeBudget
  apply Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_left (Nat.pow_le_pow_left hv 2) _)
    (block_work_bound _ _ hv)) hd)
  cases t
  · exact Nat.zero_le _
  · exact Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hd 2)

/-- Fixed-width sign/magnitude coding; zero and either endpoint of
    `Fits b` round-trip. Width never depends on satisfiability. -/
abbrev Signed (b : ℕ) := Bool × BitVec (b+1)

def encode (b : ℕ) (z : ℤ) : Signed b := (decide (z < 0),BitVec.ofNat _ z.natAbs)

def decode {b : ℕ} (z : Signed b) : ℤ :=
  if z.1 then -(z.2.toNat : ℤ) else (z.2.toNat : ℤ)

theorem decode_encode {b : ℕ} {z : ℤ} (hz : Fits b z) : decode (encode b z) = z := by
  have h : z.natAbs < 2^(b+1) :=
    Nat.lt_of_le_of_lt hz (by rw [pow_succ]; have := Nat.one_le_two_pow (n := b); omega)
  simp only [decode,encode,decide_eq_true_eq,BitVec.toNat_ofNat,Nat.mod_eq_of_lt h]
  split <;> omega

def OrderList.pairs {V : Type} [Fintype V] (L : OrderList V) : OrderList (V × V) where
  data := L.data ×ˢ L.data
  mem := by rintro ⟨a,b⟩; exact List.mem_product.mpr ⟨L.mem a,L.mem b⟩
  size := by rw [List.length_product,L.size,Fintype.card_prod]

def outputList (F G : CNF) : OrderList (Output F G) :=
  let L := vertexList (pad F) (pad G)
  let controls : OrderList Bool := ⟨[false,true],by intro i; cases i <;> simp,by simp⟩
  controls.plus (L.plus L.pairs)

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Explicit triangular coordinate order: generate ordered pairs and
    keep the last occurrence of each unordered pair. -/
def columns (L : OrderList X) : List (Col X) :=
  (none :: (L.data ×ˢ L.data).map (fun p => some s(p.1,p.2))).dedup

theorem columns_complete (L : OrderList X) (i : Col X) : i ∈ columns L := by
  rw [columns,List.mem_dedup]
  cases i with
  | none => simp
  | some e =>
    induction e using Sym2.ind with
    | _ x y =>
      exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨(x,y),
        List.mem_product.mpr ⟨L.mem _,L.mem _⟩,rfl⟩))

theorem columns_size (L : OrderList X) : (columns L).length = dim X := by
  have h : (columns L).toFinset = univ := by ext i; simp [columns_complete]
  rw [← List.toFinset_card_of_nodup (show (columns L).Nodup from List.nodup_dedup _),h,card_univ,dim]

def emit (L : OrderList X) (b : ℕ) (h : Binary X) : List (Signed b × Signed b) :=
  (columns L).map fun i => (encode b (h.num i),encode b (h.den i))

def Printed (L : OrderList X) (b : ℕ) (h : Binary X) :=
  (columns L).Nodup ∧ (∀ i, i ∈ columns L) ∧ (emit L b h).length = dim X ∧
  (emit L b h).map (fun z => (decode z.1,decode z.2)) =
    (columns L).map (fun i => (h.num i,h.den i))

theorem emit_exact (L : OrderList X) {b : ℕ} {h : Binary X} (hh : InputFits b h) :
    Printed L b h := by
  refine ⟨List.nodup_dedup _,columns_complete L,by rw [emit,List.length_map,columns_size],?_⟩
  rw [emit,List.map_map]
  apply List.map_congr_left
  intro i _
  exact Prod.ext (decode_encode (hh i).1) (decode_encode (hh i).2)

/-- Quadratic dedup comparisons on the ordered pair list, plus output
    bits (two signed binary integers per coordinate). -/
def printWork (L : OrderList X) (b : ℕ) (h : Binary X) :=
  ((L.data ×ˢ L.data).length + 1)^2 + (emit L b h).length * (2 * (b+2))

def printBudget (n : ℕ) :=
  (bitsBudget n * bitsBudget n + 1)^2 + coeffBudget n * (2 * (wordBudget n + 2))

theorem dense_output (t : Geometry) (F G : CNF) :
    Printed (outputList F G) (wordBudget (records F G)) (reduce t F G) ∧
    printWork (outputList F G) (wordBudget (records F G)) (reduce t F G) ≤ printBudget (records F G) := by
  have hp := emit_exact (outputList F G) (output_width t F G)
  have hn := bit_bound F G
  refine ⟨hp,?_⟩
  rw [printWork,List.length_product,OrderList.size,hp.2.2.1]
  exact Nat.add_le_add (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.mul_le_mul hn hn) _) _)
    (Nat.mul_le_mul_right _ (output_bound F G))

#print axioms dense_output
#print axioms reduction_iff
#print axioms coefficient_restriction
#print axioms reduction_work
#print axioms output_width
end CorrelationFacets
