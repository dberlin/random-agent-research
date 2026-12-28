module
public import SequentialChoiceParamsLog

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion
open SequentialArithmetic (Path MulPC mulStep mulCost multiply product_run)
variable {w x : ℕ}

/-- A round trip on the source tape. Make a second copy or a zero
    register of the same width, without a numerical width input. -/
inductive Clone where
  | go (src rev : List Bool)
  | back (rev src dst : List Bool)
  | halt (src dst : List Bool)

def Clone.live : Clone → Prop
  | .halt .. => False
  | _ => True

def cloneStep (copy : Bool) : Clone → Clone
  | .go (d::xs) a => .go xs (d::a)
  | .go [] a => .back a [] []
  | .back (d::a) xs ys => .back a (d::xs) ((d && copy)::ys)
  | .back [] xs ys => .halt xs ys
  | .halt xs ys => .halt xs ys

private theorem clone_walk (b : Bool) (xs a : List Bool) :
    Path (cloneStep b) Clone.live (.go xs a) (2*xs.length+1)
      (.back a xs (if b then xs else List.replicate xs.length false)) := by
  induction xs generalizing a with
  | nil => cases b <;> exact .more trivial (.nil _)
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega]
    have step := (ih (x::a)).last trivial
    cases b <;> cases x <;> exact .more trivial step

theorem clone_run (b : Bool) (xs : List Bool) :
    Path (cloneStep b) Clone.live (.go xs []) (2*xs.length+2)
      (.halt xs (if b then xs else List.replicate xs.length false)) :=
  (clone_walk b xs []).last trivial

/-- The multiplier requires two independent heads. Copy the operand,
    execute the full product path, then pop both spent input stacks. -/
inductive Square where
  | copy (pc : Clone)
  | mul (pc : MulPC)
  | clean (xs ys zs : List Bool)
  | halt (zs : List Bool)

def Square.live : Square → Prop
  | .halt .. => False
  | _ => True

def squareStep : Square → Square
  | .copy (.halt xs ys) => .mul (.right [] xs ys)
  | .copy pc => .copy (cloneStep true pc)
  | .mul (.left [] xs ys zs) => .clean xs ys zs
  | .mul pc => .mul (mulStep pc)
  | .clean (_::xs) (_::ys) zs => .clean xs ys zs
  | .clean [] [] zs => .halt zs
  | pc => pc

private theorem clean_run (xs zs : List Bool) :
    Path squareStep Square.live (.clean xs xs zs) (xs.length+1) (.halt zs) := by
  induction xs with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih => exact .more trivial ih

def squareTime (w : ℕ) := 2*w+2+1 + mulCost w w + 1 + (w+1)

theorem square_run (fit : x < 2^w) :
    Path squareStep Square.live (.copy (.go (mask w x) [])) (squareTime w)
      (.halt (mask (w+w) (x*x))) := by
  let xs := mask w x
  have len : xs.length = w := List.length_ofFn
  have a : Path squareStep Square.live _ _ _ := (clone_run true xs).lift .copy (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have b : Path squareStep Square.live _ _ _ := (product_run xs xs []).lift .mul (by
    intro pc live
    cases pc with
    | left l _ _ _ => cases l with
      | nil => exact live.elim
      | cons => exact ⟨trivial,rfl⟩
    | _ => exact ⟨trivial,rfl⟩)
  have prod : SequentialArithmetic.product xs xs = (mask (w+w) (x*x),mulCost w w) :=
    multiply fit fit
  rw [prod] at b
  have c := clean_run xs (mask (w+w) (x*x))
  rw [len] at a c
  exact (((a.last trivial).trans b).last trivial).trans c

/-- The original input length is the output width d. Save it as a
    blank register before the first squaring. The three control states
    are unrolled; no exponentiation instruction or exponent tape. -/
inductive Eighth where
  | pad (pc : Clone)
  | first (z : List Bool) (pc : Square)
  | second (z : List Bool) (pc : Square)
  | third (z : List Bool) (pc : Square)
  | halt (z pow : List Bool)

def Eighth.live : Eighth → Prop
  | .halt .. => False
  | _ => True

def eighthStep : Eighth → Eighth
  | .pad (.halt xs z) => .first z (.copy (.go xs []))
  | .pad pc => .pad (cloneStep false pc)
  | .first z (.halt xs) => .second z (.copy (.go xs []))
  | .first z pc => .first z (squareStep pc)
  | .second z (.halt xs) => .third z (.copy (.go xs []))
  | .second z pc => .second z (squareStep pc)
  | .third z (.halt xs) => .halt z xs
  | .third z pc => .third z (squareStep pc)
  | .halt z xs => .halt z xs

def eighthTime (w : ℕ) := 2*w+2+1 + squareTime w + 1 + squareTime (w+w) + 1 +
  squareTime (w+w+(w+w)) + 1

theorem eighth_run (fit : x < 2^w) :
    Path eighthStep Eighth.live (.pad (.go (mask w x) [])) (eighthTime w)
      (.halt (List.replicate w false) (mask (8*w) (x^8))) := by
  let z := List.replicate w false
  have sq {x d : ℕ} (h : x < 2^d) : x*x < 2^(d+d) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_le h h.le (Nat.two_pow_pos _)
  have a : Path eighthStep Eighth.live _ _ _ := (clone_run false (mask w x)).lift .pad (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [show (mask w x).length = w from List.length_ofFn] at a
  have b : Path eighthStep Eighth.live _ _ _ := (square_run fit).lift (.first z) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have c : Path eighthStep Eighth.live _ _ _ := (square_run (sq fit)).lift (.second z) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have e : Path eighthStep Eighth.live _ _ _ := (square_run (sq (sq fit))).lift (.third z) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [show 8*w = w+w+(w+w)+(w+w+(w+w)) by omega,
    show x^8 = (x*x*(x*x))*(x*x*(x*x)) by ring]
  exact ((((((a.last trivial).trans b).last trivial).trans c).last trivial).trans e).last trivial

theorem eighthTime_eq (w : ℕ) : eighthTime w = 63*w^2 + 79*w + 33 := by
  unfold eighthTime squareTime mulCost
  ring

#check clone_run
#print axioms clone_run
#check square_run
#print axioms square_run
#check eighth_run
#print axioms eighth_run
#check eighthTime_eq
#print axioms eighthTime_eq
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
