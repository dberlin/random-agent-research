module
public import SequentialChoiceReadFields

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime
variable {N : ℕ}

/-- Three forward streams of framed replies: one rank, one slot and a
    block of low fields for each parent. Neither old words nor sibling
    patterns are present in these streams. -/
structure Fields where
  ranks : Track
  slots : Track
  lows : Track

def Fields.nil : Fields := ⟨[],[],[]⟩

def Fields.add (x y : Fields) : Fields :=
  ⟨x.ranks ++ y.ranks,x.slots ++ y.slots,x.lows ++ y.lows⟩

/-- A group of children is generated immediately after preparing its
    parent. This avoids indexing the old row, a shared cache or a result
    vector. The directory and both zero templates are reused. -/
inductive BatchPC where
  | ready (dir m i : List Bool) (src : Track) (f : Fields) (out : Track)
  | old (dir m i : List Bool) (f : Fields) (out : Track) (pc : Pull)
  | resize (dir i : List Bool) (src : Track) (f : Fields) (out : Track) (pc : Resize)
  | rank (dir m i x : List Bool) (src slots lows out : Track) (pc : Pull)
  | lookup (m i : List Bool) (src : Track) (f : Fields) (out : Track) (pc : ReadPC)
  | slot (dir m i q : List Bool) (src ranks lows out : Track) (pc : Pull)
  | kids (dir m : List Bool) (src ranks slots : Track) (pc : Kids)
  | clear (dir m i s : List Bool) (src : Track) (f : Fields) (out : Track)
  | rewind (dir m i : List Bool) (f : Fields) (left dst : Track)
  | halt (dir m i : List Bool) (f : Fields) (dst : Track)

def BatchPC.live : BatchPC → Prop
  | .halt .. => False
  | _ => True

def batchStep : BatchPC → BatchPC
  | .ready d m i [] f o => .rewind d m i f o []
  | .ready d m i s f o => .old d m i f o (.read s [])
  | .old d m i f o (.halt s x) => .resize d i s f o (.go m x [])
  | .old d m i f o pc => .old d m i f o (pullStep pc)
  | .resize d i s f o (.halt m x) => .rank d m i x s f.slots f.lows o (.read f.ranks [])
  | .resize d i s f o pc => .resize d i s f o (resizeStep pc)
  | .rank d m i x s t l o (.halt r y) => .lookup m i s ⟨r,t,l⟩ o (readStart d x y)
  | .rank d m i x s t l o pc => .rank d m i x s t l o (pullStep pc)
  | .lookup m i s f o (.halt d q) => .slot d m i q s f.ranks f.lows o (.read f.slots [])
  | .lookup m i s f o pc => .lookup m i s f o (readStep pc)
  | .slot d m i q s r l o (.halt t x) => .kids d m s r t (.next q i x l o)
  | .slot d m i q s r l o pc => .slot d m i q s r l o (pullStep pc)
  | .kids d m s r t (.halt i x l o) => .clear d m i x s ⟨r,t,l⟩ o
  | .kids d m s r t pc => .kids d m s r t (kidStep pc)
  | .clear d m i (_::x) s f o => .clear d m i x s f o
  | .clear d m i [] s f o => .ready d m i s f o
  | .rewind d m i f (x::l) t => .rewind d m i f l (x::t)
  | .rewind d m i f [] t => .halt d m i f t
  | .halt d m i f t => .halt d m i f t

def parentFields (N u w rank slot : ℕ) (low : Group N → ℕ) : Fields :=
  ⟨record (mask (groups N-labels N) rank),record (mask w slot),row u (List.ofFn low)⟩

def parentTime (N v u w : ℕ) :=
  1 + (2*v+2) + 1 + resizeTime v (labels N) + 1 + (2*(groups N-labels N)+2) + 1 +
  readTime (labels N) (groups N-labels N) + 1 + (2*w+2) + 1 +
  (groups N * childTime (bits N) u w+1) + 1 + (w+1)

def ready (N : ℕ) (s : Track) (f : Fields) (o : Track) : BatchPC :=
  .ready (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) s f o

private theorem clear_run (d m i s : List Bool) (src : Track) (f : Fields) (o : Track) :
    Path batchStep BatchPC.live (.clear d m i s src f o) (s.length+1) (.ready d m i src f o) := by
  induction s with
  | nil => exact .more trivial (.nil _)
  | cons x s ih => exact .more trivial ih

/-- A whole parent transaction. All selectors and the previous word are
    consumed; the projected m-bit label is computed, not a further input. -/
theorem parent_run (large : 16 ≤ depth N) (v u w x rank slot : ℕ) (fit : x < 2^v)
    (low : Group N → ℕ) (s : Track) (f : Fields) (o : Track) :
    let T := Systematic.full (Systematic.directory N) (valid large).le
    let words := List.ofFn fun j : Group N => Addresses.pack u w j slot (low j) (LocalRead.rowBit T j x rank).1
    Path batchStep BatchPC.live
      (ready N (record (mask v x) ++ s) ((parentFields N u w rank slot low).add f) o)
      (parentTime N v u w) (ready N s f ((row (u+1+bits N+w) words).reverse ++ o)) := by
  let T := Systematic.full (Systematic.directory N) (valid large).le
  let m := List.replicate (labels N) false
  let i := mask (bits N) 0
  let d := directoryBits N
  let r := groups N-labels N
  let q := siblingBits T x rank
  let fields := (parentFields N u w rank slot low).add f
  let rest := Fields.mk f.ranks fields.slots fields.lows
  let words := List.ofFn fun j : Group N => Addresses.pack u w j slot (low j) (LocalRead.rowBit T j x rank).1
  let out := (row (u+1+bits N+w) words).reverse ++ o
  have a : Path batchStep BatchPC.live _ _ _ := (pull_run v x s).lift (.old d m i fields o) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have b : Path batchStep BatchPC.live _ _ _ := (resize_run v (labels N) x fit).lift
    (.resize d i s fields o) (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have c : Path batchStep BatchPC.live _ _ _ := (pull_run r rank f.ranks).lift
    (.rank d m i (mask (labels N) x) s fields.slots fields.lows o)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have e : Path batchStep BatchPC.live _ _ _ := (siblings_run large x rank).lift
    (.lookup m i s rest o) (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have g : Path batchStep BatchPC.live _ _ _ := (pull_run w slot f.slots).lift
    (.slot d m i q s f.ranks fields.lows o) (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have h : Path batchStep BatchPC.live _ _ _ := (kids_run N u w slot
    (fun j => (LocalRead.rowBit T j x rank).1) low f.lows o).lift (.kids d m s f.ranks f.slots)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have last := clear_run d m i (mask w slot) s f out
  rw [show (mask w slot).length = w from List.length_ofFn] at last
  have start : Path batchStep BatchPC.live (ready N (record (mask v x) ++ s) fields o) 1
      (.old d m i fields o (.read (record (mask v x) ++ s) [])) := by
    cases mask v x <;> exact .more trivial (.nil _)
  have p := (((((start.trans a).last trivial).trans b).last trivial).trans c).last trivial
  exact ((((((p.trans e).last trivial).trans g).last trivial).trans h).last trivial).trans last

theorem batch_finish (N : ℕ) (f : Fields) (s : Track) :
    Path batchStep BatchPC.live (ready N [] f s.reverse) (s.length+2)
      (.halt (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) f s) := by
  let d := directoryBits N
  let m := List.replicate (labels N) false
  let i := mask (bits N) 0
  have walk (l r : Track) : Path batchStep BatchPC.live (.rewind d m i f l r) (l.length+1)
      (.halt d m i f (l.reverse ++ r)) := by
    induction l generalizing r with
    | nil => exact .more trivial (.nil _)
    | cons x l ih => rw [List.reverse_cons,List.append_assoc]; exact .more trivial (ih (x::r))
  have p := walk s.reverse []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at p
  exact .more trivial p

#check parent_run
#print axioms parent_run
#check batch_finish
#print axioms batch_finish
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
