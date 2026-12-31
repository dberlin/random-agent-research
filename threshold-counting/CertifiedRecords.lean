module

public import LiteralProduct
public import Clock2Basic

@[expose] public section
namespace ThresholdCounting.Certified.Records
open ProductPanel Counted

abbrev Packet := List (List Bool)
abbrev Row := Packet × List Bool

def bits (p : Packet) := (p.map List.length).sum

def rowBits (r : Row) := bits r.1 + r.2.length

variable {I K : Type} {A : I → Type} [∀ i, DecidableEq (A i)]
    (letters : ∀ i, Roster (A i)) (io : Order I) (ko : Order K)

/-- The cell boundaries are fixed by the given alphabet rosters. -/
def width := (io.items.map fun i => (letters i).items.length).sum

def word (x : Word A) : Packet := io.items.map fun i => (Literal.oneHot letters).code i (x i)

def row (z : Word A × (K → Bool)) : Row := (word letters io z.1,ko.items.map z.2)

lemma word_injective : Function.Injective (word letters io) := by
  intro x y h
  funext i
  exact (Literal.oneHot letters).inj i (List.map_inj_left.mp h i (io.all i))

lemma row_injective : Function.Injective (row letters io ko) := by
  intro x y h
  exact Prod.ext (word_injective letters io (congrArg Prod.fst h))
    (funext fun k => List.map_inj_left.mp (congrArg Prod.snd h) k (ko.all k))

lemma word_size (x : Word A) : bits (word letters io x) = width letters io := by
  simp only [bits,word,List.map_map,Function.comp_def,Literal.oneHot,List.length_map,width]

lemma row_size (z : Word A × (K → Bool)) :
    rowBits (row letters io ko z) = width letters io + ko.items.length := by
  simp only [rowBits,row,word_size,List.length_map]

omit [∀ i, DecidableEq (A i)] in
lemma width_le {L : ℕ} (hv : io.items.length ≤ L) (hw : ∀ i, (letters i).items.length ≤ L) :
    width letters io ≤ L^2 := by
  rw [sq]
  exact (List.sum_map_le_mul io.items (fun i => (letters i).items.length)
    (fun i _ => hw i)).trans (Nat.mul_le_mul_right _ hv)

/-- Copy the selected symbols in the same one-hot dictionary representation
as the literal lookup model. Charge a full word scan per coordinate and a
write per payload bit, in addition to `cmapM`'s record cells. -/
def emitWord (x : Word A) : Counted Packet :=
  cmapM (fun i => do
    tick (io.items.length + (letters i).items.length)
    pure ((Literal.oneHot letters).code i (x i))) io.items

lemma emitWord_val (x : Word A) : (emitWord letters io x).val = word letters io x := by
  simp only [emitWord,cmapM_val,bind_val,pure_val,word]

lemma emitWord_cost {L : ℕ} (hv : io.items.length ≤ L) (hw : ∀ i, (letters i).items.length ≤ L)
    (x : Word A) : (emitWord letters io x).cost ≤ L*(L+L+1) := by
  unfold emitWord
  refine (cmapM_cost _ _ (c:=L+L) ?_).trans (Nat.mul_le_mul_right _ hv)
  intro i _
  simpa only [bind_cost,tick_cost,pure_cost,Nat.add_zero] using Nat.add_le_add hv (hw i)

/-- Both columns are fetched from the stored run, never recomputed. -/
def emitRow {m : ℕ} (z : (Fin m → Word A) × (Fin m → K → Bool)) (j : Fin m) : Counted Row := do
  tick (m+m)
  let w ← emitWord letters io (z.1 j)
  let a ← cmapM (fun k => do tick ko.items.length; pure (z.2 j k)) ko.items
  pure (w,a)

def emit (m : ℕ) (z : (Fin m → Word A) × (Fin m → K → Bool)) : Counted (List Row) := do
  tick (SizedRun.storeReads m)
  cmapM (emitRow letters io ko z) (List.finRange m)

lemma emit_val (m : ℕ) (z : (Fin m → Word A) × (Fin m → K → Bool)) :
    (emit letters io ko m z).val = List.ofFn fun j => row letters io ko (z.1 j,z.2 j) := by
  simp only [emit,bind_val,cmapM_val,emitRow,emitWord_val,pure_val,row]
  apply List.ext_getElem <;> simp

lemma emit_cost {L : ℕ} (hv : io.items.length ≤ L) (hw : ∀ i, (letters i).items.length ≤ L)
    (hk : ko.items.length ≤ L) (m : ℕ) (z : (Fin m → Word A) × (Fin m → K → Bool)) :
    (emit letters io ko m z).cost ≤ SizedRun.storeReads m +
      m*(m+m+(L*(L+L+1)+L*(L+1))+1) := by
  simp only [emit,bind_cost,tick_cost]
  apply Nat.add_le_add le_rfl
  refine (cmapM_cost _ _ (c:=m+m+(L*(L+L+1)+L*(L+1))) ?_).trans_eq (by rw [List.length_finRange])
  intro j _
  simp only [emitRow,bind_cost,tick_cost,pure_cost,Nat.add_zero]
  refine Nat.add_le_add le_rfl (Nat.add_le_add (emitWord_cost letters io hv hw _) ?_)
  refine (cmapM_cost _ _ (c:=L) ?_).trans (Nat.mul_le_mul_right _ hk)
  intro k _
  simpa only [bind_cost,tick_cost,pure_cost,Nat.add_zero] using hk

end ThresholdCounting.Certified.Records
