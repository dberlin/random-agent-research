module
public import MixedCertifiedSketchClock

@[expose] public section
namespace ThresholdCounting.Mixed.LabelTape
open Counted Sketch ProductPanel

variable {n : ℕ}

/-- Pivot address and the entire binary query label, in coordinate order. -/
abbrev Record := ℕ × List Bool

def encode (r : Row n) : Record := (r.1.val, List.ofFn r.2)

def label (r : Record) (i : Fin n) : Bool := r.2[i.val]?.getD false

theorem label_encode (r : Row n) : (label (n:=n) (encode r)) = r.2 := by
  funext i
  have hi : i.val < (List.ofFn r.2).length := by simp
  simp only [label,encode,List.getElem?_eq_getElem hi,List.getElem_ofFn,Option.getD_some]

def replies (rows : List Record) (x : Fin n → Bool) :=
  rows.map fun r => decide (dotZ (label r) x = 1)

/-- This operation only sees the printed pivot addresses and the supplied
answers. In particular a missing pivot is a pinned zero coordinate. -/
def restore (i : Fin n) : List Record → List Bool → Bool
  | r :: rs, a :: as => if r.1 = i.val then a else restore i rs as
  | _, _ => false

theorem restore_replies (rows : List (Row n)) (x : Fin n → Bool) :
    (fun i => restore i (rows.map encode) (replies (rows.map encode) x)) =
      place rows (fun v => dotZ v x) := by
  funext i
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 = i
    · simp [replies,restore,label_encode,place,h,show (encode r).1 = i.val from congrArg Fin.val h]
    · have ne : (encode r).1 ≠ i.val := fun eq => h (Fin.ext eq)
      simpa [replies,restore,label_encode,place,h,ne] using ih

/-- Pay for enumerating all indices and copying the pivot, then for
locating and writing each bit, even if the label is stored sequentially. -/
def printRow (r : Row n) : Counted Record := do
  tick ((n+2)^2)
  let bits ← cmapM (fun i => do tick (n+2); pure (r.2 i)) (List.finRange n)
  pure (r.1.val,bits)

theorem printRow_val (r : Row n) : (printRow r).val = encode r := by
  simp only [printRow,bind_val,pure_val,cmapM_val,encode,List.ofFn_eq_map]

private theorem printRow_cost (r : Row n) :
    (printRow r).cost ≤ (n+2)^2 + n*(n+2+1) := by
  simp only [printRow,bind_cost,tick_cost,pure_cost,Nat.add_zero]
  have c := cmapM_cost (fun i => do tick (n+2); pure (r.2 i)) (List.finRange n)
    (c:=n+2) (fun _ _ => by simp only [bind_cost,tick_cost,pure_cost,Nat.add_zero,le_refl])
  rw [List.length_finRange] at c
  exact Nat.add_le_add_left c _

def publish (run : Counted (List (Row n))) : Counted (List Record) := do
  let rows ← run
  cmapM printRow rows

theorem publish_val (run : Counted (List (Row n))) :
    (publish run).val = run.val.map encode := by
  simp only [publish,bind_val,cmapM_val,printRow_val]

private theorem copy_price {X m : ℕ} (big : 2 ≤ X) (hn : n ≤ X) (hm : m ≤ n) :
    m*((n+2)^2+n*(n+2+1)+1) ≤ X^16 := by
  have : Fact (2 ≤ X) := ⟨big⟩
  have : Fact (1 ≤ 1) := ⟨le_rfl⟩
  have : Pw X 1 n 1 0 := ⟨by simpa using hn⟩
  have : Pw X 1 m 1 0 := ⟨by simpa using hm.trans hn⟩
  exact Pw.bound1 X _ big (by decide)

theorem publish_cost (run : Counted (List (Row n))) {X e : ℕ} (big : 2 ≤ X) (hn : n ≤ X)
    (red : Reduced run.val) (he : 1 ≤ e) (cost : run.cost ≤ X^e) :
    (publish run).cost ≤ X^(e+16) := by
  have h := cmapM_cost printRow run.val (fun r _ => printRow_cost r)
  rw [publish,bind_cost]
  exact (Nat.add_le_add cost (h.trans (copy_price big hn red.length_le))).trans
    (pow_add_pow_le big he (by decide))

end ThresholdCounting.Mixed.LabelTape
