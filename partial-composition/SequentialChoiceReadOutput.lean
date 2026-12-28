module
public import SequentialChoiceReadStack

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime.Addresses.StageSynthesis.IndexConversion (flatBits flatBits_length)
open BitTime
variable {N : ℕ} {l : List ℕ}

/-- Output tape writer, including the color bit. Reuse the same width
    template on every word, including for truncation and padding. -/
inductive Writer where
  | color (c : Bool) (template : List Bool) (src : Track)
  | next (template : List Bool) (src : Track) (out : List Bool)
  | pull (template out : List Bool) (pc : Pull)
  | resize (src : Track) (out : List Bool) (pc : Resize)
  | write (template : List Bool) (src : Track) (word out : List Bool)
  | rewind (template left out : List Bool)
  | halt (template out : List Bool)

def Writer.live : Writer → Prop
  | .halt .. => False
  | _ => True

def writerStep : Writer → Writer
  | .color c t s => .next t s [c]
  | .next t [] o => .rewind t o []
  | .next t s o => .pull t o (.read s [])
  | .pull t o (.halt s x) => .resize s o (.go t x [])
  | .pull t o pc => .pull t o (pullStep pc)
  | .resize s o (.halt t x) => .write t s x o
  | .resize s o pc => .resize s o (resizeStep pc)
  | .write t s (x::w) o => .write t s w (x::o)
  | .write t s [] o => .next t s o
  | .rewind t (x::l) o => .rewind t l (x::o)
  | .rewind t [] o => .halt t o
  | .halt t o => .halt t o

def wordTime (v d : ℕ) := 1+(2*v+2)+1+resizeTime v d+1+(d+1)

def writerTime (n v d : ℕ) := 1+n*wordTime v d+(n*d+1+2)

private theorem push_run (s : Track) (t x o : List Bool) :
    Path writerStep Writer.live (.write t s x o) (x.length+1) (.next t s (x.reverse ++ o)) := by
  induction x generalizing o with
  | nil => exact .more trivial (.nil _)
  | cons y x ih => rw [List.reverse_cons,List.append_assoc]; exact .more trivial (ih (y::o))

private theorem words_run (v d : ℕ) (xs : List ℕ) (fit : ∀ x ∈ xs, x < 2^v) (o : List Bool) :
    let t := List.replicate d false
    Path writerStep Writer.live (.next t (row v xs) o) (xs.length*wordTime v d)
      (.next t [] ((flatBits d xs).reverse ++ o)) := by
  induction xs generalizing o with
  | nil => rw [List.length_nil,Nat.zero_mul]; exact .nil _
  | cons x xs ih =>
    let t := List.replicate d false
    let s := row v xs
    have start : Path writerStep Writer.live (.next t (record (mask v x) ++ s) o) 1
        (.pull t o (.read (record (mask v x) ++ s) [])) := by
      cases mask v x <;> exact .more trivial (.nil _)
    have a : Path writerStep Writer.live _ _ _ := (pull_run v x s).lift (.pull t o)
      (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
    have b : Path writerStep Writer.live _ _ _ := (resize_run v d x (fit x (by simp))).lift (.resize s o)
      (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
    have c := push_run s t (mask d x) o
    rw [show (mask d x).length = d from List.length_ofFn] at c
    have p := ((((start.trans a).last trivial).trans b).last trivial).trans c
    have q := ih (fun y hy => fit y (List.mem_cons_of_mem _ hy)) ((mask d x).reverse ++ o)
    dsimp only
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm (xs.length*wordTime v d),flatBits,
      List.flatMap_cons,List.reverse_append,List.append_assoc]
    exact p.trans q

private theorem rewind_run (t xs o : List Bool) :
    Path writerStep Writer.live (.rewind t xs o) (xs.length+1) (.halt t (xs.reverse ++ o)) := by
  induction xs generalizing o with
  | nil => exact .more trivial (.nil _)
  | cons y xs ih => rw [List.reverse_cons,List.append_assoc]; exact .more trivial (ih (y::o))

theorem writer_run (v d : ℕ) (c : Bool) (xs : List ℕ) (fit : ∀ x ∈ xs, x < 2^v) :
    let t := List.replicate d false
    Path writerStep Writer.live (.color c t (row v xs)) (writerTime xs.length v d)
      (.halt t (c :: flatBits d xs)) := by
  let t := List.replicate d false
  have a : Path writerStep Writer.live (.color c t (row v xs)) 1 (.next t (row v xs) [c]) :=
    .more trivial (.nil _)
  have p := a.trans (words_run v d xs fit [c])
  have q := rewind_run t ((flatBits d xs).reverse ++ [c]) []
  rw [List.length_append,List.length_reverse,flatBits_length,List.reverse_append,List.reverse_reverse,
    List.append_nil] at q
  rw [writerTime,show 1+xs.length*wordTime v d+(xs.length*d+1+2) =
    1+xs.length*wordTime v d+1+(xs.length*d+1+1) by omega]
  exact (p.last trivial).trans q

inductive DecodePC where
  | eval (template : List Bool) (pc : StackPC)
  | output (dir m i : List Bool) (f : Fields) (pc : Writer)

def DecodePC.live : DecodePC → Prop
  | .output _ _ _ _ (.halt ..) => False
  | _ => True

def decodeStep : DecodePC → DecodePC
  | .eval t (.halt c d m i f xs) => .output d m i f (.color c t xs)
  | .eval t pc => .eval t (stackStep pc)
  | .output d m i f pc => .output d m i f (writerStep pc)

def decodeTime (d : ℕ) (a : Addresses.Bank N l) :=
  stageTime a+1+1+writerTime (groups N^l.length) (stageWidth a) d

def decodeStart (d : ℕ) (b : ℕ → Bool) (a : Addresses.Bank N l) : DecodePC :=
  .eval (List.replicate d false) (stackStart N (seedDigit b a) (stageFields b a .nil))

def decoded (N d : ℕ) (out : List Bool) : DecodePC :=
  .output (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) .nil
    (.halt (List.replicate d false) out)

theorem decode_run (large : 16 ≤ depth N) (d : ℕ) (b : ℕ → Bool) (a : Addresses.Bank N l) :
    let T := Systematic.full (Systematic.directory N) (valid large).le
    let z := Addresses.evaluate T b a
    Path decodeStep DecodePC.live (decodeStart d b a) (decodeTime d a)
      (decoded N d (z.1 :: flatBits d z.2.toList)) := by
  let T := Systematic.full (Systematic.directory N) (valid large).le
  let z := Addresses.evaluate T b a
  have fit (x : ℕ) (hx : x ∈ z.2.toList) : x < 2^stageWidth a := by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
    rw [Vector.getElem_toList]
    exact stage_fit T b a ⟨i,by simpa using hi⟩
  have p : Path decodeStep DecodePC.live _ _ _ := (stack_run large b a).lift
    (.eval (List.replicate d false)) (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have q : Path decodeStep DecodePC.live _ _ _ := (writer_run (stageWidth a) d z.1 z.2.toList fit).lift
    (.output (directoryBits N) (List.replicate (labels N) false) (mask (bits N) 0) .nil)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [Vector.length_toList] at q
  exact (p.last trivial).trans q

#check writer_run
#print axioms writer_run
#check decode_run
#print axioms decode_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
