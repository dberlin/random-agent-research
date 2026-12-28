module
public import UniformSeek

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- Enter with three unary counters. The logarithm counter `e` holds
    ceil(log₂ d), where d is the input length, so e-1 is the depth. -/
inductive PlanPC where
  | fuel (a B e f : ℕ)
  | find (pc : Seek)
  | spend (a : ℕ) (pc : Spend)

def PlanPC.live : PlanPC → Prop
  | .spend _ pc => pc.live
  | _ => True

def planStep : PlanPC → PlanPC
  | .fuel a B (e+1) f => .fuel a B e (f+4)
  | .fuel a B 0 f => .find (.copy f a B 0 0)
  | .find (.done a j s) => .spend a (.draw j 4 s [true,true,true,true,false])
  | .find pc => .find (seekStep pc)
  | .spend a pc => .spend a (spendStep pc)

private theorem fuel_run (a B e f : ℕ) :
    Path planStep PlanPC.live (.fuel a B e f) (e+1) (.find (.copy (f+4*e) a B 0 0)) := by
  induction e generalizing f with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact .more trivial (.nil _)
  | succ e ih => rw [show f+4*(e+1) = f+4+4*e by omega]; exact .more trivial (ih (f+4))

private theorem fill_length (n t s : ℕ) : (plan.fillTail n t s).length = n := by
  induction n generalizing t s with
  | zero => rfl
  | succ n ih => rw [plan.fillTail]; split <;> simp [ih]

private theorem floor_sum (l : List ℕ) (h : ∀ t ∈ l, 4 ≤ t) : 4*l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨lo,rest⟩ := List.forall_mem_cons.mp h
    have := ih rest
    rw [List.length_cons,List.sum_cons,Nat.mul_succ]; omega

def tailCount (N : ℕ) := plan.seek (bits N) (budget N) (4*(depth N+1)) 0 4 (bits N+4)

theorem tail_spec (large : 16 ≤ depth N) :
    let n := tailCount N
    let a := bits N
    let B := budget N
    let x := surplus B a n
    n+1 = (plan N).length ∧ x+4 ≤ B ∧
      plan N = 4 :: plan.fillTail n 4 (x+n*4) := by
  intro n a B x
  have len : (plan N).length = n+1 := by rw [plan,List.length_cons,fill_length]; rfl
  obtain ⟨_,_,_,lo,_,total,_⟩ := plan_spec large
  have low := floor_sum _ lo
  rw [len] at low total
  change (n+1)*a + (plan N).sum = B at total
  have eq : x + (n+1)*a + 4*(n+1) = B := by
    unfold x surplus; rw [Nat.mul_add,Nat.mul_comm (n+1) 4]; omega
  have res : B-(n+1)*a-4 = x+n*4 := by omega
  refine ⟨len.symm,by omega,?_⟩
  change 4 :: plan.fillTail n 4 (B-(n+1)*a-4) = _
  rw [res]

def setupPrice (N : ℕ) :=
  depth N+1 + seekPrice (budget N) (bits N) (4*(depth N+1)) + 1 +
    (tailCount N+1)*(8*budget N+12)

/-- Produce the complete chronological unary tape. The `a` register is
    restored rather than copied or re-supplied by the caller. -/
theorem plan_run (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    Within planStep PlanPC.live (.fuel (bits N) (d-68) (Nat.clog 2 d-1) 4) (setupPrice N)
      (.spend (bits N) (.done (pack (plan N) []))) := by
  let a := bits N
  let B := budget N
  let n := tailCount N
  let x := surplus B a n
  obtain ⟨_,hx,planEq⟩ := tail_spec large
  have p := fuel_run a B (depth N) 4
  rw [show 4+4*depth N = 4*(depth N+1) by omega] at p
  obtain ⟨i,hi,q⟩ := seek_run B a (4*(depth N+1))
  have q' : Path planStep PlanPC.live _ _ _ := q.lift .find
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  obtain ⟨j,hj,r⟩ := spend_run B n 4 x [true,true,true,true,false] le_rfl (by omega) hx
  have r' : Path planStep PlanPC.live _ _ _ := r.lift (.spend a) (by intro pc live; exact ⟨live,rfl⟩)
  dsimp only
  rw [BitTime.Addresses.StageSynthesis.floor_eq,show Nat.log 2 N+1-68 = budget N by unfold budget; omega,
    planEq,pack]
  refine ⟨_,?_,((p.trans q').last trivial).trans r'⟩
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl hi) le_rfl) hj

/-- A quadratic bound in N suffices; the search and allocation do not
    access the index. -/
theorem setup_bound (large : 16 ≤ depth N) : setupPrice N ≤ 256*N^2 := by
  have sz := base_size large
  have d : Nat.log 2 N+1 ≤ N := Nat.log_lt_self 2 (by omega)
  have e : depth N ≤ Nat.log 2 N := Nat.log_le_self _ _
  have b : budget N ≤ N := by unfold budget; omega
  have k : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have a : bits N ≤ N := Nat.lt_two_pow_self.le.trans k
  have h := (plan_spec large).2.1
  have len := (tail_spec large).1
  have r := Nat.mul_le_mul (show 4*(depth N+1)+1 ≤ 5*N by omega)
    (show roundPrice (budget N) (bits N) ≤ 7*N by unfold roundPrice; omega)
  have s := Nat.mul_le_mul (show tailCount N+1 ≤ 5*N by omega)
    (show 8*budget N+12 ≤ 9*N by omega)
  rw [show 5*N*(7*N) = 35*N^2 by ring] at r
  rw [show 5*N*(9*N) = 45*N^2 by ring] at s
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  unfold setupPrice seekPrice; omega

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
