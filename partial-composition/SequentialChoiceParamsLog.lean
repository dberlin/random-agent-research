module
public import SequentialChoiceInitLoop

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion hiding value
open SequentialArithmetic (Path Op value value_lt value_cell sub_exact scan_size)
variable {x w : ℕ}

/- For x > 0 the required exponent is the length of the significant
   part of x-1, *not* of x. Subtract in the forward direction, then
   read high-first, skipping leading zeros. The input is consumed and
   the result is unary. Exact powers of two need no special case. -/
inductive RoundLog where
  | go (borrow : Bool) (xs rev : List Bool)
  | back (seen : Bool) (rev : List Bool) (out : List Unit)
  | halt (out : List Unit)

def RoundLog.live : RoundLog → Prop
  | .halt .. => False
  | _ => True

def logStep : RoundLog → RoundLog
  | .go c (b::xs) r =>
    let d := Op.sub.bit c b false
    .go d.2 xs (d.1::r)
  | .go _ [] r => .back false r []
  | .back seen (b::r) u =>
    if seen || b then .back true r (()::u) else .back false r u
  | .back _ [] u => .halt u
  | .halt u => .halt u

private def significant : List Bool → ℕ
  | [] => 0
  | b::xs => if 0 < significant xs ∨ b = true then significant xs + 1 else 0

private theorem significant_le (xs : List Bool) (n : ℕ) :
    significant xs ≤ n ↔ value xs < 2^n := by
  induction xs generalizing n with
  | nil => exact iff_of_true (Nat.zero_le _) (Nat.two_pow_pos n)
  | cons b xs ih =>
    have z := ih 0
    rw [pow_zero] at z
    rw [significant,value]
    cases n with
    | zero =>
      rw [pow_zero]
      cases b
      · simp only [Bool.toNat_false,Bool.false_eq_true,or_false]; split <;> omega
      · simp only [Bool.toNat_true,or_true,↓reduceIte]; omega
    | succ n =>
      have bound := ih n
      rw [pow_succ]
      cases b
      · simp only [Bool.toNat_false,Bool.false_eq_true,or_false]; split <;> omega
      · simp only [Bool.toNat_true,or_true,↓reduceIte]; omega

private theorem walk (xs r : List Bool) (c : Bool) :
    let n := significant (SequentialArithmetic.scan .sub c xs []).out
    Path logStep RoundLog.live (.go c xs r) (2*xs.length+1)
      (.back (decide (0 < n)) r (List.replicate n ())) := by
  induction xs generalizing c r with
  | nil => exact .more trivial (.nil _)
  | cons x xs ih =>
    let d := Op.sub.bit c x false
    let ys := (SequentialArithmetic.scan .sub d.2 xs []).out
    have tail := (ih (d.1::r) d.2).last trivial
    change Path logStep RoundLog.live _ _ (logStep (.back (decide (0 < significant ys))
      (d.1::r) (List.replicate (significant ys) ()))) at tail
    change Path logStep RoundLog.live _ _ (.back (decide (0 < significant (d.1::ys))) r
      (List.replicate (significant (d.1::ys)) ()))
    rw [List.length_cons,show 2*(xs.length+1)+1 = 2*xs.length+1+1+1 by omega]
    refine .more trivial ?_
    change Path logStep RoundLog.live (.go d.2 xs (d.1::r)) _ _
    cases h : d.1 <;> cases hlen : significant ys
    all_goals
      simp [h,hlen,logStep,significant,List.replicate_succ] at tail ⊢
      exact tail

private theorem log_size (pos : 0 < x) (fit : x < 2^w) :
    significant (SequentialArithmetic.scan .sub true (mask w x) []).out = Nat.clog 2 x := by
  let r := SequentialArithmetic.scan .sub true (mask w x) []
  have len : r.out.length = w := (scan_size _ _ _ _).1.trans List.length_ofFn
  have bound := value_lt r.out
  rw [len] at bound
  have sub := sub_exact true (mask w x) [] (Nat.zero_le _)
  change value r.out + 0 + 1 = value (mask w x) + 2^(mask w x).length*r.flag.toNat at sub
  rw [show value (mask w x) = x from value_cell fit,
    show (mask w x).length = w from List.length_ofFn] at sub
  have eq : value r.out + 1 = x := by
    cases h : r.flag <;> rw [h] at sub <;>
      simp only [Bool.toNat_true,Bool.toNat_false,Nat.mul_one,Nat.mul_zero] at sub <;> omega
  apply le_antisymm
  · apply (significant_le r.out _).mpr
    exact eq.le.trans (Nat.le_pow_clog (by decide : 1 < 2) x)
  · apply Nat.clog_le_of_le_pow
    exact eq.ge.trans ((significant_le r.out _).mp le_rfl)

theorem log_run (pos : 0 < x) (fit : x < 2^w) :
    Path logStep RoundLog.live (.go true (mask w x) []) (2*w+2)
      (.halt (List.replicate (Nat.clog 2 x) ())) := by
  have p := walk (mask w x) [] true
  dsimp only at p
  rw [show (mask w x).length = w from List.length_ofFn,log_size pos fit] at p
  exact p.last trivial

/- Consume unary marks by an in-place increment of the padded result
   word per mark. The supplied all-zero tape sets the width. -/
inductive CountUp where
  | next (marks : List Unit) (xs : List Bool)
  | inc (marks : List Unit) (carry : Bool) (xs rev : List Bool)
  | back (marks : List Unit) (rev xs : List Bool)
  | halt (xs : List Bool)

def CountUp.live : CountUp → Prop
  | .halt .. => False
  | _ => True

def countStep : CountUp → CountUp
  | .next (_::u) xs => .inc u true xs []
  | .next [] xs => .halt xs
  | .inc u c (b::xs) r => .inc u (b && c) xs ((b ^^ c)::r)
  | .inc u _ [] r => .back u r []
  | .back u (b::r) xs => .back u r (b::xs)
  | .back u [] xs => .next u xs
  | .halt xs => .halt xs

private theorem split_mask (n x : ℕ) : mask (n+1) x = x.testBit 0 :: mask n (x/2) := by
  simp [mask,List.ofFn_succ,Nat.testBit_succ]

private theorem inc_run (u : List Unit) (w x : ℕ) (c : Bool) (r : List Bool) :
    Path countStep CountUp.live (.inc u c (mask w x) r) (2*w+1)
      (.back u r (mask w (x+c.toNat))) := by
  induction w generalizing x c r with
  | zero => exact .more trivial (.nil _)
  | succ w ih =>
    let a := x.testBit 0
    have lo : (x+c.toNat).testBit 0 = (a ^^ c) := by
      unfold a; rw [Nat.testBit_zero,Nat.testBit_zero]
      cases c <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.xor_true,Bool.xor_false,
        Nat.add_zero]
      apply Bool.eq_iff_iff.mpr
      simp
      omega
    have hi : (x+c.toNat)/2 = x/2 + (a && c).toNat := by
      unfold a; rw [Nat.testBit_zero]
      by_cases h : x%2 = 1 <;> cases c <;> simp [h] <;> omega
    rw [split_mask,split_mask,lo,hi,show 2*(w+1)+1 = 2*w+1+1+1 by omega]
    exact .more trivial ((ih (x/2) (a && c) ((a ^^ c)::r)).last trivial)

private theorem from_run (n w x : ℕ) :
    Path countStep CountUp.live (.next (List.replicate n ()) (mask w x)) (n*(2*w+3)+1)
      (.halt (mask w (x+n))) := by
  induction n generalizing x with
  | zero => rw [Nat.zero_mul]; exact .more trivial (.nil _)
  | succ n ih =>
    have one : Path countStep CountUp.live (.next (List.replicate (n+1) ()) (mask w x))
        (2*w+3) (.next (List.replicate n ()) (mask w (x+1))) := by
      rw [List.replicate_succ]
      exact .more trivial ((inc_run (List.replicate n ()) w x true []).last trivial)
    rw [Nat.succ_mul,show n*(2*w+3)+(2*w+3)+1 = (2*w+3)+(n*(2*w+3)+1) by omega,
      show x+(n+1) = x+1+n by omega]
    exact one.trans (ih (x+1))

theorem count_run (w n : ℕ) :
    Path countStep CountUp.live (.next (List.replicate n ()) (List.replicate w false))
      (n*(2*w+3)+1) (.halt (mask w n)) := by
  have z : mask w 0 = List.replicate w false := by
    apply List.ext_getElem
    · simp [mask]
    · intro j _ _; simp [mask]
  have p := from_run n w 0
  rw [z,Nat.zero_add] at p
  exact p

/-- Consume the exponent marks and place the one after that many low
    zeros. The remaining high padding stays at home beyond the one. -/
inductive OneHot where
  | go (marks left : List Unit) (xs : List Bool)
  | back (left : List Unit) (xs : List Bool)
  | halt (xs : List Bool)

def OneHot.live : OneHot → Prop
  | .halt .. => False
  | _ => True

def hotStep : OneHot → OneHot
  | .go (_::u) a (_::xs) => .go u (()::a) xs
  | .go [] a (_::xs) => .back a (true::xs)
  | .back (_::a) xs => .back a (false::xs)
  | .back [] xs => .halt xs
  | pc => pc

private theorem hot_walk (n w : ℕ) (fit : n < w) (a : List Unit) :
    Path hotStep OneHot.live (.go (List.replicate n ()) a (List.replicate w false))
      (2*n+1) (.back a (mask w (2^n))) := by
  induction n generalizing w a with
  | zero =>
    cases w with
    | zero => omega
    | succ w =>
      have z : mask w 0 = List.replicate w false := by
        apply List.ext_getElem
        · simp [mask]
        · intro j _ _; simp [mask]
      rw [List.replicate_succ,split_mask,pow_zero,show 1/2 = 0 by decide,z]
      exact .more trivial (.nil _)
  | succ n ih =>
    cases w with
    | zero => omega
    | succ w =>
      have lo : (2^(n+1) : ℕ).testBit 0 = false := by rw [Nat.testBit_zero,pow_succ]; simp
      rw [List.replicate_succ,List.replicate_succ,split_mask,lo,
        show 2^(n+1)/2 = (2:ℕ)^n by rw [pow_succ]; omega,
        show 2*(n+1)+1 = 2*n+1+1+1 by omega]
      exact .more trivial ((ih w (by omega) (()::a)).last trivial)

theorem hot_run (fit : x < w) :
    Path hotStep OneHot.live (.go (List.replicate x ()) [] (List.replicate w false))
      (2*x+2) (.halt (mask w (2^x))) :=
  (hot_walk x w fit []).last trivial

#check log_run
#print axioms log_run
#check count_run
#print axioms count_run
#check hot_run
#print axioms hot_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
