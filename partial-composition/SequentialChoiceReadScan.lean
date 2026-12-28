module
public import SequentialChoiceDirectoryBinary

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime.Addresses.StageSynthesis.IndexConversion (flatBits flatBits_length)

/-- The selector heads and the reversed high result stay parked while
    folding one column. The two sides of the directory form a zipper. -/
structure Selectors where
  label : List Bool
  rank : List Bool
  high : List Bool

inductive ReadPC where
  | seed (rank dir : List Bool) (pc : Clone)
  | next (sel : Selectors) (dir left acc : List Bool)
  | go (sel : Selectors) (enable : Bool) (dir left acc rev : List Bool)
  | back (sel : Selectors) (dir left rev acc : List Bool)
  | rewind (left dir acc high : List Bool)
  | copyHigh (dir acc high out : List Bool)
  | turn (dir acc rev out : List Bool)
  | copyLow (dir rev out : List Bool)
  | halt (dir out : List Bool)

def ReadPC.live : ReadPC → Prop
  | .halt .. => False
  | _ => True

/-- Read every stored bit once, also on deselected columns. The implicit
    high unit in a rank column contributes precisely its selector digit.
    Return the directory home, then form the sibling word low first. -/
def readStep : ReadPC → ReadPC
  | .seed r d (.halt x z) => .next ⟨x,r,[]⟩ d [] z
  | .seed r d pc => .seed r d (cloneStep false pc)
  | .next ⟨b::x,r,h⟩ d l a => .go ⟨x,r,h⟩ b d l a []
  | .next ⟨[],b::r,h⟩ d l a => .go ⟨[],r,b::h⟩ b d l a []
  | .next ⟨[],[],h⟩ [] l a => .rewind l [] a h
  | .go s b (x::d) l (y::a) v => .go s b d (x::l) a ((y ^^ (b && x))::v)
  | .go s _ d l [] v => .back s d l v []
  | .back s d l (y::v) a => .back s d l v (y::a)
  | .back s d l [] a => .next s d l a
  | .rewind (x::l) d a h => .rewind l (x::d) a h
  | .rewind [] d a h => .copyHigh d a h []
  | .copyHigh d a (x::h) o => .copyHigh d a h (x::o)
  | .copyHigh d a [] o => .turn d a [] o
  | .turn d (x::a) r o => .turn d a (x::r) o
  | .turn d [] r o => .copyLow d r o
  | .copyLow d (x::r) o => .copyLow d r (x::o)
  | .copyLow d [] o => .halt d o
  | pc => pc

def readStart (dir label rank : List Bool) : ReadPC := .seed rank dir (.go label [])

private theorem split_mask (w x : ℕ) : mask (w+1) x = x.testBit 0 :: mask w (x/2) := by
  simp [mask,List.ofFn_succ,Nat.testBit_succ]

private theorem column_run (s : Selectors) (b : Bool) (m x y : ℕ) (d l r : List Bool) :
    Path readStep ReadPC.live (.go s b (mask m x ++ d) l (mask m y) r) (2*m+1)
      (.back s d ((mask m x).reverse ++ l) r (mask m (y ^^^ (if b then x else 0)))) := by
  induction m generalizing x y l r with
  | zero => cases d <;> exact .more trivial (.nil _)
  | succ m ih =>
    have bit : (y ^^^ (if b then x else 0)).testBit 0 = (y.testBit 0 ^^ (b && x.testBit 0)) := by
      rw [Nat.testBit_xor]; cases b <;> simp
    have div : (y ^^^ (if b then x else 0))/2 = y/2 ^^^ (if b then x/2 else 0) := by
      change (y ^^^ (if b then x else 0))/2^1 = _
      rw [Nat.xor_div_two_pow]; cases b <;> simp
    rw [split_mask,split_mask,split_mask,bit,div,List.reverse_cons,List.append_assoc,
      show 2*(m+1)+1 = 2*m+1+1+1 by omega]
    exact .more trivial ((ih (x/2) (y/2) (x.testBit 0::l)
      ((y.testBit 0 ^^ (b && x.testBit 0))::r)).last trivial)

def columnBits (m n : ℕ) (c : ℕ → ℕ) := flatBits m (List.ofFn fun i : Fin n => c i.val)

private def feed (rank : Bool) (todo later high : List Bool) : Selectors :=
  if rank then ⟨[],todo,high⟩ else ⟨todo,later,high⟩

private theorem one (rank : Bool) (m x y : ℕ) (b : Bool) (todo later high d l : List Bool) :
    Path readStep ReadPC.live
      (.next (feed rank (b::todo) later high) (mask m x ++ d) l (mask m y)) (2*m+3)
      (.next (feed rank todo later (if rank then b::high else high)) d
        ((mask m x).reverse ++ l) (mask m (y ^^^ (if b then x else 0)))) := by
  have p := (column_run (feed rank todo later (if rank then b::high else high)) b m x y d l []).last trivial
  cases rank <;> exact .more trivial p

private theorem fold_run (rank : Bool) (m n : ℕ) (c : ℕ → ℕ) (x start : ℕ)
    (todo later high d l : List Bool) :
    let bits := columnBits m n c
    Path readStep ReadPC.live
      (.next (feed rank (mask n x ++ todo) later high) (bits ++ d) l (mask m start))
      (n*(2*m+3)) (.next (feed rank todo later (if rank then (mask n x).reverse ++ high else high))
        d (bits.reverse ++ l) (mask m (start ^^^ applyColumns c n x))) := by
  induction n generalizing todo d with
  | zero =>
    rw [Nat.zero_mul,applyColumns,Nat.xor_zero]
    cases rank <;> exact .nil _
  | succ n ih =>
    have last : mask (n+1) x = mask n x ++ [x.testBit n] := by
      unfold mask; rw [List.ofFn_succ']; exact List.concat_eq_append
    have col : columnBits m (n+1) c = columnBits m n c ++ mask m (c n) := by
      have f : (List.ofFn fun i : Fin (n+1) => c i.val) =
          (List.ofFn fun i : Fin n => c i.val) ++ [c n] := by
        rw [List.ofFn_succ']; exact List.concat_eq_append
      unfold columnBits flatBits
      rw [f,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      rfl
    let h := if rank then (mask n x).reverse ++ high else high
    have step := one rank m (c n) (start ^^^ applyColumns c n x) (x.testBit n) todo later h d
      ((columnBits m n c).reverse ++ l)
    have path := (ih (x.testBit n::todo) (mask m (c n) ++ d)).trans step
    dsimp only
    rw [last,col,List.append_assoc,List.append_assoc,applyColumns,← Nat.xor_assoc,
      List.reverse_append,List.reverse_append,List.append_assoc,List.append_assoc,Nat.succ_mul]
    cases rank <;> exact path

private theorem finish (dir a h : List Bool) :
    Path readStep ReadPC.live (.next ⟨[],[],h.reverse⟩ [] dir.reverse a)
      (dir.length+h.length+2*a.length+5) (.halt dir (a ++ h)) := by
  have rewind (l d : List Bool) : Path readStep ReadPC.live (.rewind l d a h.reverse)
      (l.length+1) (.copyHigh (l.reverse ++ d) a h.reverse []) := by
    induction l generalizing d with
    | nil => exact .more trivial (.nil _)
    | cons x l ih => rw [List.reverse_cons,List.append_assoc]; exact .more trivial (ih (x::d))
  have copy (l o : List Bool) : Path readStep ReadPC.live (.copyHigh dir a l o)
      (l.length+1) (.turn dir a [] (l.reverse ++ o)) := by
    induction l generalizing o with
    | nil => exact .more trivial (.nil _)
    | cons x l ih => rw [List.reverse_cons,List.append_assoc]; exact .more trivial (ih (x::o))
  have low (xs r : List Bool) : Path readStep ReadPC.live (.turn dir xs r h)
      (2*xs.length+1) (.copyLow dir r (xs ++ h)) := by
    induction xs generalizing r with
    | nil => exact .more trivial (.nil _)
    | cons x xs ih =>
      rw [List.length_cons,show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega]
      exact .more trivial ((ih (x::r)).last trivial)
  have p := rewind dir.reverse []
  have q := copy h.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at p q
  rw [show dir.length+h.length+2*a.length+5 = dir.length+1+(h.length+1)+(2*a.length+1)+1+1 by omega]
  exact .more trivial (((p.trans q).trans (low a [])).last trivial)

def readTime (m n : ℕ) := 2*m+3 + m*(2*m+3) + n*(2*m+3) + ((m+n)*m+n+2*m+5)

/-- An entire packed bank pass. The two column functions only specify
    the input bits and the output; the machine sees no functions or widths. -/
theorem packed_read (m n : ℕ) (c e : ℕ → ℕ) (x y : ℕ) :
    let dir := columnBits m m c ++ columnBits m n e
    let out := mask m (applyColumns c m x ^^^ applyColumns e n y) ++ mask n y
    Path readStep ReadPC.live (readStart dir (mask m x) (mask n y)) (readTime m n)
      (.halt dir out) := by
  let dir := columnBits m m c ++ columnBits m n e
  have zero : List.replicate m false = mask m 0 := by
    apply List.ext_getElem
    · simp [mask]
    · intro i _ _; simp [mask]
  have p : Path readStep ReadPC.live _ _ _ := (clone_run false (mask m x)).lift (.seed (mask n y) dir)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [show (mask m x).length = m from List.length_ofFn,zero] at p
  have q := fold_run false m m c x 0 [] (mask n y) [] (columnBits m n e) []
  have r := fold_run true m n e y (applyColumns c m x) [] [] [] [] (columnBits m m c).reverse
  simp only [List.append_nil,Nat.zero_xor] at q r
  rw [← List.reverse_append] at r
  let low := mask m (applyColumns c m x ^^^ applyColumns e n y)
  have last := finish dir low (mask n y)
  have size : dir.length = (m+n)*m := by
    simp only [dir,columnBits,List.length_append,flatBits_length,List.length_ofFn,Nat.add_mul]
  rw [size,show low.length = m from List.length_ofFn,show (mask n y).length = n from List.length_ofFn] at last
  exact (((p.last trivial).trans q).trans r).trans last

#check packed_read
#print axioms packed_read
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
