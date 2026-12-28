module
public import SequentialChoiceParamsPower

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- Read the length of the actual input. The outward pass counts unary
    marks, the return restores the source, makes a working copy and
    allocates a zero register. Count the marks in binary in that register. -/
inductive Measure where
  | go (xs rev : List Bool) (u : List Unit)
  | back (rev xs ys z : List Bool) (u : List Unit)
  | count (xs ys : List Bool) (pc : CountUp)
  | halt (src work width : List Bool)

def Measure.live : Measure → Prop
  | .halt .. => False
  | _ => True

def measureStep : Measure → Measure
  | .go (x::xs) a u => .go xs (x::a) (()::u)
  | .go [] a u => .back a [] [] [] u
  | .back (x::a) xs ys z u => .back a (x::xs) (x::ys) (false::z) u
  | .back [] xs ys z u => .count xs ys (.next u z)
  | .count xs ys (.halt d) => .halt xs ys d
  | .count xs ys pc => .count xs ys (countStep pc)
  | .halt xs ys d => .halt xs ys d

private theorem measure_walk (xs a : List Bool) (u : List Unit) :
    Path measureStep Measure.live (.go xs a u) (2*xs.length+1)
      (.back a xs xs (List.replicate xs.length false) (List.replicate xs.length () ++ u)) := by
  induction xs generalizing a u with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih =>
    rw [List.length_cons,List.replicate_succ,List.replicate_add,List.append_assoc,
      show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega]
    exact .more trivial ((ih (x::a) (()::u)).last trivial)

def measureTime (d : ℕ) := 2*d+2 + (d*(2*d+3)+1) + 1

theorem measure_run (xs : List Bool) :
    Path measureStep Measure.live (.go xs [] []) (measureTime xs.length)
      (.halt xs xs (mask xs.length xs.length)) := by
  have p := measure_walk xs [] []
  rw [List.append_nil] at p
  have q : Path measureStep Measure.live _ _ _ := (count_run xs.length xs.length).lift
    (.count xs xs) (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  exact ((p.last trivial).trans q).last trivial

/-- Compute m = ceil(log2(N^8)), then k = 2^ceil(log2(128m)).
    `shift` has eight control states, not a variable-size arithmetic
    register. The seven low zeros are each emitted in their own tick. -/
inductive Dimensions where
  | power (pc : Eighth)
  | firstLog (z : List Bool) (pc : RoundLog)
  | encode (pc : CountUp)
  | copy (pc : Clone)
  | pad (m : List Bool) (pc : Clone)
  | shift (phase : Fin 8) (m z xs : List Bool)
  | secondLog (m z : List Bool) (pc : RoundLog)
  | powerOfTwo (m : List Bool) (pc : OneHot)
  | halt (m k : List Bool)

def Dimensions.live : Dimensions → Prop
  | .halt .. => False
  | _ => True

def dimStep : Dimensions → Dimensions
  | .power (.halt z xs) => .firstLog z (.go true xs [])
  | .power pc => .power (eighthStep pc)
  | .firstLog z (.halt u) => .encode (.next u z)
  | .firstLog z pc => .firstLog z (logStep pc)
  | .encode (.halt m) => .copy (.go m [])
  | .encode pc => .encode (countStep pc)
  | .copy (.halt m xs) => .pad m (.go xs [])
  | .copy pc => .copy (cloneStep true pc)
  | .pad m (.halt xs z) => .shift 7 m z xs
  | .pad m pc => .pad m (cloneStep false pc)
  | .shift ⟨0,_⟩ m z xs => .secondLog m z (.go true xs [])
  | .shift ⟨n+1,h⟩ m z xs => .shift ⟨n,by omega⟩ m z (false::xs)
  | .secondLog m z (.halt u) => .powerOfTwo m (.go u [] z)
  | .secondLog m z pc => .secondLog m z (logStep pc)
  | .powerOfTwo m (.halt k) => .halt m k
  | .powerOfTwo m pc => .powerOfTwo m (hotStep pc)
  | .halt m k => .halt m k

private theorem shift_run (m z : List Bool) (n : ℕ) (hn : n < 8) (w x : ℕ) :
    Path dimStep Dimensions.live (.shift ⟨n,hn⟩ m z (mask w x)) (n+1)
      (.secondLog m z (.go true (mask (w+n) (2^n*x)) [])) := by
  induction n generalizing w x with
  | zero => rw [pow_zero,one_mul]; exact .more trivial (.nil _)
  | succ n ih =>
    have eq : mask (w+1) (2*x) = false::mask w x := by
      simp [mask,List.ofFn_succ,Nat.testBit_zero,Nat.testBit_succ]
    have p := ih (by omega) (w+1) (2*x)
    rw [eq,show w+1+n = w+(n+1) by omega,← Nat.mul_assoc,← pow_succ] at p
    exact .more trivial p

def dimTime (d m b : ℕ) := eighthTime d + 1 + (2*(8*d)+2) + 1 + (m*(2*d+3)+1) + 1 +
  (2*d+2) + 1 + (2*d+2) + 1 + 8 + (2*(d+7)+2) + 1 + (2*b+2) + 1

/-- Fits needed for the rounding stage, with d the length of the input.
    k's fit is strict, so the one-hot writer can place the top bit. -/
private theorem room (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    0 < N ∧ 0 < labels N ∧ labels N < 2^d ∧ bits N < d := by
  have n := base_size large
  have pos : 0 < labels N := Nat.clog_pos (by decide)
    (lt_of_lt_of_le (by decide : 1 < 2^8) (Nat.pow_le_pow_left (by omega : 2 ≤ N) 8))
  have g : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have m := (group_bound large).1
  have fit := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  refine ⟨by omega,pos,by omega,?_⟩
  by_contra! h
  have lo : 2^(Nat.log 2 N+1) ≤ groups N := Nat.pow_le_pow_right (by decide : 0 < 2) h
  omega

theorem dimensions_run (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    Path dimStep Dimensions.live (.power (.pad (.go (mask d N) [])))
      (dimTime d (labels N) (bits N)) (.halt (mask d (labels N)) (mask d (groups N))) := by
  let d := Nat.log 2 N+1
  let z := List.replicate d false
  let m := mask d (labels N)
  obtain ⟨pos,pm,fm,fb⟩ := room large
  have fit : N < 2^d := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  have pow : N^8 < 2^(8*d) := by
    rw [Nat.mul_comm 8,pow_mul]
    exact Nat.pow_lt_pow_left fit (by decide)
  have mul : 128*labels N < 2^(d+7) := by
    rw [pow_add,Nat.mul_comm (2^d)]
    exact Nat.mul_lt_mul_of_pos_left fm (by decide : 0 < 128)
  have a : Path dimStep Dimensions.live _ _ _ := (eighth_run fit).lift .power (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have b : Path dimStep Dimensions.live _ _ _ := (log_run (by positivity) pow).lift (.firstLog z) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have c : Path dimStep Dimensions.live _ _ _ := (count_run d (labels N)).lift .encode (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have e : Path dimStep Dimensions.live _ _ _ := (clone_run true m).lift .copy (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have f : Path dimStep Dimensions.live _ _ _ := (clone_run false m).lift (.pad m) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [show m.length = d from List.length_ofFn] at e f
  have g := shift_run m z 7 (by decide) d (labels N)
  have h : Path dimStep Dimensions.live _ _ _ := (log_run (by positivity) mul).lift (.secondLog m z) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have i : Path dimStep Dimensions.live _ _ _ := (hot_run fb).lift (.powerOfTwo m) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have first := ((((a.last trivial).trans b).last trivial).trans c).last trivial
  have second := (((first.trans e).last trivial).trans f).last trivial
  exact ((((second.trans g).trans h).last trivial).trans i).last trivial

/-- N itself is retained along with d, m, k; no dimension, allocation
    tape or exponent is supplied to the initial control state. -/
inductive Params where
  | measure (pc : Measure)
  | dims (src width : List Bool) (pc : Dimensions)
  | halt (src width m k : List Bool)

def Params.live : Params → Prop
  | .halt .. => False
  | _ => True

def paramStep : Params → Params
  | .measure (.halt src work d) => .dims src d (.power (.pad (.go work [])))
  | .measure pc => .measure (measureStep pc)
  | .dims src d (.halt m k) => .halt src d m k
  | .dims src d pc => .dims src d (dimStep pc)
  | .halt src d m k => .halt src d m k

def paramTime (d m b : ℕ) := measureTime d + 1 + dimTime d m b + 1

def paramStart (xs : List Bool) : Params := .measure (.go xs [] [])

theorem params_run (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    let src := mask d N
    Path paramStep Params.live (paramStart src) (paramTime d (labels N) (bits N))
      (.halt src (mask d d) (mask d (labels N)) (mask d (groups N))) := by
  let d := Nat.log 2 N+1
  let src := mask d N
  have a : Path paramStep Params.live _ _ _ := (measure_run src).lift .measure (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [show src.length = d from List.length_ofFn] at a
  have b : Path paramStep Params.live _ _ _ := (dimensions_run large).lift (.dims src (mask d d)) (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  exact ((a.last trivial).trans b).last trivial

/-- Generating the parameters, including the handoff to the sweep. -/
theorem params_budget (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    paramTime d (labels N) (bits N) + 1 ≤ 512*d^2 := by
  let d := Nat.log 2 N+1
  have pos : 1 ≤ d := Nat.succ_pos _
  have bd : bits N < d := (room large).2.2.2
  have bound : labels N ≤ 8*d := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
  have count := Nat.mul_le_mul bound (show 2*d+3 ≤ 5*d by omega)
  rw [show 8*d*(5*d) = 40*d^2 by ring] at count
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) d
  change paramTime d (labels N) (bits N) + 1 ≤ 512*d^2
  rw [paramTime,measureTime,dimTime,eighthTime_eq,show d*(2*d+3) = 2*d^2+3*d by ring]
  omega

#check measure_run
#print axioms measure_run
#check dimensions_run
#print axioms dimensions_run
#check params_run
#print axioms params_run
#check params_budget
#print axioms params_budget
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
