module
public import SequentialChoiceReadKids

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)

/-- Unframe one field at the head of a sequential stream. -/
inductive Pull where
  | read (src : Track) (rev : List Bool)
  | back (src : Track) (rev word : List Bool)
  | halt (src : Track) (word : List Bool)

def Pull.live : Pull → Prop
  | .halt .. => False
  | _ => True

def pullStep : Pull → Pull
  | .read (some b::s) r => .read s (b::r)
  | .read (none::s) r => .back s r []
  | .back s (b::r) w => .back s r (b::w)
  | .back s [] w => .halt s w
  | pc => pc

private theorem pull_walk (xs : List Bool) (s : Track) (r : List Bool) :
    Path pullStep Pull.live (.read (record xs ++ s) r) (2*xs.length+1) (.back s r xs) := by
  induction xs generalizing r with
  | nil => exact .more trivial (.nil _)
  | cons b xs ih =>
    rw [List.length_cons,show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega]
    exact .more trivial ((ih (b::r)).last trivial)

theorem pull_run (w x : ℕ) (s : Track) :
    Path pullStep Pull.live (.read (record (mask w x) ++ s) []) (2*w+2) (.halt s (mask w x)) := by
  have p := pull_walk (mask w x) s []
  rw [show (mask w x).length = w from List.length_ofFn] at p
  exact p.last trivial

/- Project a word to precisely as many low bits as there are cells on
   the template tape, extending by zero if needed. The template returns
   home unchanged. Bits above the requested width are actually erased. -/
inductive Resize where
  | go (template word rev : List Bool)
  | drop (word rev : List Bool)
  | back (rev template word : List Bool)
  | halt (template word : List Bool)

def Resize.live : Resize → Prop
  | .halt .. => False
  | _ => True

def resizeStep : Resize → Resize
  | .go (_::t) (b::w) r => .go t w (b::r)
  | .go (_::t) [] r => .go t [] (false::r)
  | .go [] w r => .drop w r
  | .drop (_::w) r => .drop w r
  | .drop [] r => .back r [] []
  | .back (b::r) t w => .back r (false::t) (b::w)
  | .back [] t w => .halt t w
  | .halt t w => .halt t w

private theorem split (n x : ℕ) : mask (n+1) x = x.testBit 0 :: mask n (x/2) := by
  simp [mask,List.ofFn_succ,Nat.testBit_succ]

private theorem resize_walk (w n x : ℕ) (fit : x < 2^w) (r : List Bool) :
    Path resizeStep Resize.live (.go (List.replicate n false) (mask w x) r)
      (2*n+(w-n)+2) (.back r (List.replicate n false) (mask n x)) := by
  induction n generalizing w x r with
  | zero =>
    have drop (ys : List Bool) : Path resizeStep Resize.live (.drop ys r) (ys.length+1)
        (.back r [] []) := by
      induction ys with
      | nil => exact .more trivial (.nil _)
      | cons y ys ih => exact .more trivial ih
    have h := drop (mask w x)
    rw [show (mask w x).length = w from List.length_ofFn] at h
    rw [Nat.sub_zero,Nat.mul_zero,Nat.zero_add]
    exact .more trivial h
  | succ n ih =>
    cases w with
    | zero =>
      have : x = 0 := by simpa using fit
      subst x
      rw [List.replicate_succ,split,show 2*(n+1)+(0-(n+1))+2 = 2*n+(0-n)+2+1+1 by omega]
      exact .more trivial ((ih 0 0 (by decide) (false::r)).last trivial)
    | succ w =>
      rw [pow_succ] at fit
      rw [List.replicate_succ,split w,split n,show 2*(n+1)+(w+1-(n+1))+2 =
        2*n+(w-n)+2+1+1 by omega]
      exact .more trivial ((ih w (x/2) (by omega) (x.testBit 0::r)).last trivial)

def resizeTime (w n : ℕ) := 2*n+(w-n)+3

theorem resize_run (w n x : ℕ) (fit : x < 2^w) :
    Path resizeStep Resize.live (.go (List.replicate n false) (mask w x) [])
      (resizeTime w n) (.halt (List.replicate n false) (mask n x)) :=
  (resize_walk w n x fit []).last trivial

theorem zero_mask (n : ℕ) : mask n 0 = List.replicate n false := by
  apply List.ext_getElem
  · simp [mask]
  · intro i _ _; simp [mask]

#check pull_run
#print axioms pull_run
#check resize_run
#print axioms resize_run
#check zero_mask
#print axioms zero_mask
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
