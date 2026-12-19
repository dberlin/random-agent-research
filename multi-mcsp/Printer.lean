module

public import Reduction
public import Tableau

/- The `Run.cost` annotations assume indicator arrays for bit masks and ordered
   endpoints for edges. Lean bounds the assigned counts; neither the storage
   representation nor its machine operations are formalized here. -/

@[expose] public section
namespace Multi.Printer
noncomputable section
open Finset
open scoped Classical
open SignedRepair (Run)

variable {α β : Type} {n : ℕ}

/-- Full scans charge even failed tests. -/
def select (B : Finset α) (test : α → Run Bool) : Run (Finset α) :=
  ⟨B.filter (fun a => (test a).value = true), ∑ a ∈ B, (1 + (test a).cost)⟩

theorem select_cost {B : Finset α} {test : α → Run Bool} {k : ℕ}
    (h : ∀ a, (test a).cost ≤ k) : (select B test).cost ≤ B.card * (1+k) := by
  unfold select
  simpa using sum_le_card_nsmul B (fun a => 1 + (test a).cost) (1+k)
    (fun a _ => Nat.add_le_add_left (h a) _)

/-- Construct one output record for every input record, retaining order. -/
def collect (f : α → Run β) : List α → Run (List β)
  | [] => ⟨[],0⟩
  | a :: l =>
    let u := f a
    let r := collect f l
    ⟨u.value :: r.value, 1 + u.cost + r.cost⟩

theorem collect_value (f : α → Run β) (l : List α) :
    (collect f l).value = l.map fun x => (f x).value := by
  induction l <;> simp_all [collect]

theorem collect_cost (f : α → Run β) (l : List α) (k : ℕ) (h : ∀ a ∈ l, (f a).cost ≤ k) :
    (collect f l).cost ≤ l.length * (1+k) := by
  induction l with
  | nil => simp [collect]
  | cons a l ih =>
    simp only [collect,List.length_cons,add_mul,one_mul]
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    have := h a (List.mem_cons_self ..)
    omega

/-- Scan both directions. Writing the same undirected edge twice sets the
    same flag. The input matrix is materialized by the tableau printer. -/
def graphRun (g : SignedRepair.Graph n) : Run (Finset (Finset (Fin n))) :=
  let bad := select (univ ×ˢ univ) (fun p : Fin n × Fin n =>
    ⟨decide (p.1 ≠ p.2) && !g p.1 p.2, 4⟩)
  ⟨bad.value.image (fun p => {p.1, p.2}), bad.cost + n*n⟩

theorem graph_value (g : SignedRepair.Graph n) : (graphRun g).value = conflicts g := by
  simp [graphRun, select, conflicts]

theorem graph_cost (g : SignedRepair.Graph n) : (graphRun g).cost ≤ n*n*6 := by
  simp [graphRun, select]; omega

/-- Enumerate masks rather than families of masks. For each mask test
    membership in a block or equality to a through-block prefix, followed
    by the single-label containment and size tests. -/
def maskTest (S : Fin n → Finset (CodeBit n)) (a : Finset (CodeBit n)) : Run Bool :=
  let q := fun x : CodeBit n => index x / Nat.log 2 n
  let tagged := select (range 256) fun j =>
    let hits := select univ fun i =>
      ⟨decide (Blocks.through q (S i) j = a), 3 * Fintype.card (CodeBit n) + 1⟩
    ⟨decide (a ⊆ Blocks.block q j) || decide hits.value.Nonempty,
      hits.cost + 3 * Fintype.card (CodeBit n) + 3⟩
  let localTo := select univ fun i => ⟨decide (a ⊆ S i), Fintype.card (CodeBit n)⟩
  ⟨decide tagged.value.Nonempty && decide (2 ≤ a.card) && decide localTo.value.Nonempty,
    tagged.cost + localTo.cost + Fintype.card (CodeBit n) + 4⟩

def dictRun (S : Fin n → Finset (CodeBit n)) := select univ (maskTest S)

private theorem hit {B : Finset α} {f : α → Run Bool} :
    (select B f).value.Nonempty ↔ ∃ i ∈ B, (f i).value = true := by
  simp [select, Finset.Nonempty]

theorem dict_value (S : Fin n → Finset (CodeBit n)) :
    (dictRun S).value = dictionaryOf S 128 index := by
  ext a
  change a ∈ (univ.filter fun x => (maskTest S x).value = true) ↔ _
  simp only [maskTest, mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, hit, mem_range,
    dictionaryOf, Blocks.family, Blocks.pool, mem_biUnion, mem_union, mem_powerset,
    mem_image, Fintype.card_fin, and_assoc]

def maskCost (v b : ℕ) :=
  256 * (1 + (v * (1 + (3*b + 1)) + 3*b + 3)) + v * (1+b) + b + 4

theorem mask_cost (S : Fin n → Finset (CodeBit n)) (a : Finset (CodeBit n)) :
    (maskTest S a).cost ≤ maskCost n (Fintype.card (CodeBit n)) := by
  simp [maskTest, select, maskCost]

theorem dict_cost (S : Fin n → Finset (CodeBit n)) :
    (dictRun S).cost ≤ rows (CodeBit n) * (1 + maskCost n (Fintype.card (CodeBit n))) := by
  refine (select_cost (mask_cost S)).trans (Nat.mul_le_mul_right _ ?_)
  simp [rows]

/-- Store the full indicator vector of a column. Every row is visited,
    including rows on which the guard is false. -/
def column (guarded : Bool) (a : Finset (CodeBit n)) : Run (Bits (CodeBit n)) :=
  let tab := select univ (fun p : Bool × Finset (CodeBit n) =>
    ⟨(!guarded || p.1) && decide (a ⊆ p.2), Fintype.card (CodeBit n) + 3⟩)
  ⟨fun p => decide (p ∈ tab.value), tab.cost⟩

theorem plain_value (a : Finset (CodeBit n)) : (column false a).value = printBits (mono a) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [column,select,printBits]
  rfl

theorem guarded_value (S : Fin n → Finset (CodeBit n)) (e : Finset (Fin n)) :
    (column true (e.biUnion S)).value = printBits (edge S e) := by
  funext p
  apply Bool.eq_iff_iff.mpr
  simp [column,select,printBits,edge,both,guard,mono]

theorem column_cost (b : Bool) (a : Finset (CodeBit n)) :
    (column b a).cost = rows (CodeBit n) * (1 + (Fintype.card (CodeBit n) + 3)) := by
  simp [column,select,rows]

/-- A quadratic comparison allowance for sorting both lists of masks. -/
def sortCost (m b : ℕ) := (m+1)^2 * (b+1)^2

def printRun (S : Fin n → Finset (CodeBit n)) (A : Finset (Finset (CodeBit n)))
    (E : Finset (Finset (Fin n))) : Run (List (Bits (CodeBit n))) :=
  let u := collect (column false) (ordered index A)
  let v := collect (fun e : Finset (Fin n) =>
    let t := column true (e.biUnion S)
    ⟨t.value, t.cost + e.card * Fintype.card (CodeBit n)⟩) (ordered Fin.val E)
  ⟨u.value ++ v.value, sortCost (A.card + E.card) (Fintype.card (CodeBit n)) + u.cost + v.cost⟩

theorem print_value (S : Fin n → Finset (CodeBit n)) (A : Finset (Finset (CodeBit n)))
    (E : Finset (Finset (Fin n))) :
    (printRun S A E).value = emit index Fin.val S A E := by
  simp only [printRun, collect_value, plain_value, guarded_value, emit]

def printCost (m b r : ℕ) := sortCost m b + m * (1 + (r * (1+(b+3)) + 2*b))

theorem print_cost (S : Fin n → Finset (CodeBit n)) (A : Finset (Finset (CodeBit n)))
    {E : Finset (Finset (Fin n))} (hg : Graph E) :
    (printRun S A E).cost ≤ printCost (A.card + E.card) (Fintype.card (CodeBit n)) (rows (CodeBit n)) := by
  unfold printRun printCost
  dsimp only
  rw [add_assoc, add_mul]
  apply Nat.add_le_add_left
  nth_rw 1 [← ordered_length index A]
  nth_rw 1 [← ordered_length Fin.val E]
  apply Nat.add_le_add
  · apply collect_cost; intro a _; rw [column_cost]; exact Nat.le_add_right ..
  · apply collect_cost; intro e he
    simp only [column_cost, hg e ((ordered_mem ..).mp he), le_refl]

end
end Multi.Printer
