module
public import SequentialChoiceParamsSweep

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {m : ℕ}

/- The jth cursor is a single one at j, shifted off the end after the
   first m columns. At that point use complemented history digits instead
   of cursor digits. A return pass writes the positive inverse wires and
   accumulates parity; the high input digit is held in finite control.
   The output is packed: no history separators are copied to it. -/
inductive DirectoryPC where
  | measure (first : Bool) (s : Track) (rev cursor : List Bool)
  | restore (s : Track) (rev cursor idx : List Bool)
  | read (active : Bool) (s : Track) (idx bits marks out : List Bool)
  | inv (active high parity : Bool) (s : Track) (bits marks idx word out : List Bool)
  | emit (active : Bool) (s : Track) (idx word out : List Bool)
  | clear (idx out : List Bool)
  | rewind (out dst : List Bool)
  | halt (dst : List Bool)

def DirectoryPC.live : DirectoryPC → Prop
  | .halt .. => False
  | _ => True

def directoryStep : DirectoryPC → DirectoryPC
  | .measure b (some x::s) l c => .measure false s (x::l) (b::c)
  | .measure _ (none::s) l c => .restore (none::s) l c []
  | .restore s (x::l) (b::c) i => .restore (some x::s) l c (b::i)
  | .restore s [] [] i => .read true s i [] [] []
  | .read a (some x::s) (b::i) r l o =>
    .read a s i ((if a then b else !x)::r) (b::l) o
  | .read a (none::s) [] (h::r) (b::l) o => .inv (a && !b) h h s r l [] [] o
  | .inv a h p s (x::r) (b::l) i w o =>
    let d := x ^^ h
    .inv a h (p ^^ d) s r l (b::i) (d::w) o
  | .inv a _ p s [] [] i w o => .emit a s (false::i) (p::w) o
  | .emit a s i (x::w) o => .emit a s i w (x::o)
  | .emit a s i [] o => .read a s i [] [] o
  | .read _ [] i [] [] o => .clear i o
  | .clear (_::i) o => .clear i o
  | .clear [] o => .rewind o []
  | .rewind (x::o) t => .rewind o (x::t)
  | .rewind [] t => .halt t
  | pc => pc

def directoryStart (s : Track) : DirectoryPC := .measure true s [] []

private theorem measure_record (xs : List Bool) (s : Track) (l c : List Bool) (first : Bool) :
    Path directoryStep DirectoryPC.live (.measure first (record xs ++ s) l c) (2*xs.length+1)
      (.restore (record xs ++ s) l c (mask xs.length first.toNat)) := by
  induction xs generalizing first l c with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih =>
    have split : mask (xs.length+1) first.toNat = first :: mask xs.length false.toNat := by
      cases first <;> simp [mask,List.ofFn_succ,Nat.testBit_succ]
    rw [List.length_cons,split,show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega]
    exact .more trivial ((ih (x::l) (first::c) false).last trivial)

private theorem read_record (a : Bool) (xs ys : List Bool) (len : ys.length = xs.length)
    (s : Track) (r l o : List Bool) :
    Path directoryStep DirectoryPC.live (.read a (record xs ++ s) ys r l o) xs.length
      (.read a (none::s) [] ((if a then ys else xs.map (!·)).reverse ++ r)
        (ys.reverse ++ l) o) := by
  induction xs generalizing ys r l with
  | nil =>
    have : ys = [] := List.eq_nil_of_length_eq_zero len
    subst ys; cases a <;> exact .nil _
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      cases a <;> simp only [List.map_cons,List.reverse_cons,List.length_cons,List.append_assoc,
        List.cons_append,List.nil_append,Bool.false_eq_true,↓reduceIte]
      · exact .more trivial (ih ys (Nat.succ.inj len) ((!x)::r) (y::l))
      · exact .more trivial (ih ys (Nat.succ.inj len) (y::r) (y::l))

private def wires (x : ℕ) (h : Bool) (n : ℕ) :=
  List.ofFn fun j : Fin n => x.testBit j.val ^^ h

private theorem mask_last (n x : ℕ) :
    mask (n+1) x = mask n x ++ [x.testBit n] := by
  unfold mask
  rw [List.ofFn_succ']
  exact List.concat_eq_append

private theorem inverse_walk (a h : Bool) (s : Track) (x y n : ℕ) (p : Bool)
    (i w o : List Bool) :
    Path directoryStep DirectoryPC.live
      (.inv a h p s (mask n x).reverse (mask n y).reverse i w o) n
      (.inv a h (p ^^ h ^^ (toggleAux x h n).2.1) s [] []
        (mask n y ++ i) (wires x h n ++ w) o) := by
  induction n generalizing p i w with
  | zero => cases p <;> cases h <;> exact .nil _
  | succ n ih =>
    have wire : wires x h (n+1) = wires x h n ++ [x.testBit n ^^ h] := by
      unfold wires
      rw [List.ofFn_succ']
      exact List.concat_eq_append
    have parity : (p ^^ h ^^ (toggleAux x h (n+1)).2.1) =
        (p ^^ (x.testBit n ^^ h) ^^ h ^^ (toggleAux x h n).2.1) := by
      rw [(toggle_parity x h).2]
      cases p <;> cases (toggleAux x h n).2.1 <;> cases (x.testBit n ^^ h) <;> cases h <;> rfl
    rw [mask_last,mask_last,wire,parity,List.reverse_append,List.reverse_append,
      List.append_assoc,List.append_assoc]
    exact .more trivial (ih (p ^^ (x.testBit n ^^ h)) (y.testBit n::i)
      ((x.testBit n ^^ h)::w))

private theorem inverse_bits (n x : ℕ) :
    mask (n+1) (Systematic.inverse n x) =
      (toggleAux x (x.testBit n) n).2.1 :: wires x (x.testBit n) n := by
  let h := x.testBit n
  have eq : (togglePack (toggleAux x h n)).1 = Systematic.inverse n x :=
    congrArg Prod.fst (toggle_spec n x)
  obtain ⟨low,high⟩ := toggle_bits x h n
  rw [eq] at low high
  unfold mask wires
  rw [List.ofFn_succ]
  refine congrArg₂ List.cons low ?_
  apply congrArg List.ofFn
  funext j
  exact (high j.val).trans (ite_eq_left j.isLt)

private theorem emit_bits (a : Bool) (s : Track) (i xs o : List Bool) :
    Path directoryStep DirectoryPC.live (.emit a s i xs o) (xs.length+1)
      (.read a s i [] [] (xs.reverse ++ o)) := by
  induction xs generalizing o with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih =>
    rw [List.length_cons,List.reverse_cons,List.append_assoc]
    exact .more trivial (ih (x::o))

/-- Numeric specifications of a single column, not subroutines of the
    controller. `join 0` complements exactly m low digits. -/
def dirInput (j : ℕ) (x : Fin (2^m)) := if j < m then 2^j else (join 0 x).val

def dirWord (j : ℕ) (x : Fin (2^m)) := Systematic.inverse (m-1) (dirInput j x) % 2^m

def dirAt (m j : ℕ) (s : Track) (o : List Bool) : DirectoryPC :=
  .read (decide (j < m)) s (mask m (2^j)) [] [] o

private theorem input_bits (j : ℕ) (x : Fin (2^m)) :
    (if decide (j < m) then mask m (2^j) else (mask m x.val).map (!·)) =
      mask m (dirInput j x) := by
  have same : (join 0 x).val = (complement x).val := by simp [join,complement]
  simp only [decide_eq_true_eq,dirInput,same,← complement_mask]
  split <;> rfl

private theorem dir_pass_succ (n j : ℕ) (x : Fin (2^(n+1))) (s : Track) (o : List Bool) :
    Path directoryStep DirectoryPC.live (dirAt (n+1) j (record (mask (n+1) x.val) ++ s) o)
      (3*(n+1)+2) (dirAt (n+1) (j+1) s ((mask (n+1) (dirWord j x)).reverse ++ o)) := by
  let a := decide (j < n+1)
  let z := dirInput j x
  let h := z.testBit n
  let b := decide (j+1 < n+1)
  have shift : mask (n+1) (2^(j+1)) = false :: mask n (2^j) := by
    simp [mask,List.ofFn_succ,Nat.testBit_succ,pow_succ,Nat.testBit_zero]
  have act : (a && !(2^j : ℕ).testBit n) = b := by
    apply Bool.eq_iff_iff.mpr
    simp [a,b,Nat.testBit_two_pow]; omega
  have mod : mask (n+1) (dirWord j x) = mask (n+1) (Systematic.inverse n z) := by
    apply List.ext_getElem
    · simp [mask]
    · intro i _ _
      simp [dirWord,z,mask,Nat.testBit_mod_two_pow]
  have start := read_record (decide (j < n+1)) (mask (n+1) x.val) (mask (n+1) (2^j))
    (by simp [mask]) s [] [] o
  rw [input_bits j x,List.append_nil,List.append_nil,
    show (mask (n+1) x.val).length = n+1 from List.length_ofFn] at start
  have high : Path directoryStep DirectoryPC.live
      (dirAt (n+1) j (record (mask (n+1) x.val) ++ s) o) (n+1+1)
      (.inv b h h s (mask n z).reverse (mask n (2^j)).reverse [] [] o) := by
    have head (v : ℕ) : (mask (n+1) v).reverse = v.testBit n :: (mask n v).reverse := by
      rw [mask_last,List.reverse_append]; rfl
    change Path directoryStep DirectoryPC.live _ _ (.read a (none::s) []
      (mask (n+1) z).reverse (mask (n+1) (2^j)).reverse o) at start
    rw [head,head] at start
    rw [← act]
    exact start.last trivial
  have mid := inverse_walk b h s z (2^j) n h [] [] o
  rw [List.append_nil,List.append_nil,Bool.xor_self,Bool.false_xor] at mid
  have endWord : Path directoryStep DirectoryPC.live
      (dirAt (n+1) j (record (mask (n+1) x.val) ++ s) o) (n+1+1+n+1)
      (.emit b s (mask (n+1) (2^(j+1))) (mask (n+1) (dirWord j x)) o) := by
    rw [shift,mod,inverse_bits]
    exact (high.trans mid).last trivial
  have last := emit_bits b s (mask (n+1) (2^(j+1))) (mask (n+1) (dirWord j x)) o
  rw [show (mask (n+1) (dirWord j x)).length = n+1 from List.length_ofFn] at last
  rw [show 3*(n+1)+2 = n+1+1+n+1+(n+1+1) by omega]
  exact endWord.trans last

theorem directory_pass (pos : 0 < m) (j : ℕ) (x : Fin (2^m)) (s : Track) (o : List Bool) :
    Path directoryStep DirectoryPC.live (dirAt m j (record (mask m x.val) ++ s) o)
      (3*m+2) (dirAt m (j+1) s ((mask m (dirWord j x)).reverse ++ o)) := by
  cases m with
  | zero => omega
  | succ n => exact dir_pass_succ n j x s o

theorem directory_begin (pos : 0 < m) (x : ℕ) (s : Track) :
    let src := record (mask m x) ++ s
    Path directoryStep DirectoryPC.live (directoryStart src) (2*m+2) (dirAt m 0 src []) := by
  have p := measure_record (mask m x) s [] [] true
  rw [show (mask m x).length = m from List.length_ofFn] at p
  simp only [dirAt,pos,decide_true]
  exact p.last trivial

#check directory_pass
#print axioms directory_pass
#check directory_begin
#print axioms directory_begin
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
