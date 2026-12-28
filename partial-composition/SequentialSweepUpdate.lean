module
public import SequentialSweep
public import SweepScale

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic
variable {m n : ℕ}

/-- After the permutation, a single low-first scan overwrites the
    translated tape with the sum. The two Boolean registers hold the
    delayed original bit (the shift) and the incoming carry. -/
inductive Update where
  | perm (pc : State)
  | add (idx : List Bool) (delay carry : Bool) (s t left written : Track)
  | back (idx : List Bool) (left written s out : Track)
  | halt (idx : List Bool) (s out : Track)

def Update.live : Update → Prop
  | .halt .. => False
  | _ => True

def updateStep : Update → Update
  | .perm (.halt i s t) => .add i false false s t [] []
  | .perm pc => .perm (tick pc)
  | .add i d c (some x::s) (some y::t) a b =>
    let r := (Op.add true).bit c d y
    .add i x r.2 s t (some x::a) (some r.1::b)
  | .add i _ _ (none::s) (none::t) a b => .add i false false s t (none::a) (none::b)
  | .add i _ _ [] [] a b => .back i a b [] []
  | .back i (x::a) (y::b) s t => .back i a b (x::s) (y::t)
  | .back i [] [] s t => .halt i s t
  | pc => pc

private def total (x y : ℕ) (d c : Bool) := 2*x + d.toNat + y + c.toNat

private theorem digit (x y : ℕ) (d c : Bool) :
    let r := (Op.add true).bit c d (y.testBit 0)
    (total x y d c).testBit 0 = r.1 ∧
      total x y d c / 2 = total (x/2) (y/2) (x.testBit 0) r.2 := by
  let r := (Op.add true).bit c d (y.testBit 0)
  have gate : r.1.toNat + 2*r.2.toNat = d.toNat + (y.testBit 0).toNat + c.toNat := by
    unfold r; cases c <;> cases d <;> cases y.testBit 0 <;> rfl
  have bit (a : ℕ) : (a.testBit 0).toNat = a % 2 := by
    rw [Nat.testBit_zero]
    by_cases h : a % 2 = 1
    · simp [h]
    · simp [show a % 2 = 0 by omega]
  have eq : total x y d c = r.1.toNat + 2*total (x/2) (y/2) (x.testBit 0) r.2 := by
    rw [bit y] at gate
    unfold total; rw [bit x]; omega
  change (total x y d c).testBit 0 = r.1 ∧ total x y d c / 2 =
    total (x/2) (y/2) (x.testBit 0) r.2
  rw [eq,Nat.testBit_zero]
  cases r.1 <;> simp only [Bool.toNat_false,Bool.toNat_true,decide_eq_false_iff_not,
    decide_eq_true_eq] <;> omega

private theorem split_mask (w x : ℕ) :
    record (mask (w+1) x) = some (x.testBit 0) :: record (mask w (x/2)) := by
  simp [mask,record,List.ofFn_succ,Nat.testBit_succ]

/-- The continuation starts past the separator. On the return path the
    same separator and all of this word's cells are crossed in reverse. -/
private theorem add_record (i : List Bool) (s t out : Track)
    (rest : ∀ a b, Path updateStep Update.live (.add i false false s t a b) n
      (.back i a b s out)) (w x y : ℕ) (d c : Bool) (a b : Track) :
    Path updateStep Update.live
      (.add i d c (record (mask w x) ++ s) (record (mask w y) ++ t) a b)
      (n + 2*(w+1))
      (.back i a b (record (mask w x) ++ s) (record (mask w (total x y d c)) ++ out)) := by
  induction w generalizing x y d c a b with
  | zero => exact .more trivial ((rest (none::a) (none::b)).last trivial)
  | succ w ih =>
    obtain ⟨lo,hi⟩ := digit x y d c
    rw [split_mask,split_mask,split_mask,lo,hi,
      show n + 2*(w+1+1) = (n + 2*(w+1))+1+1 by omega]
    let r := (Op.add true).bit c d (y.testBit 0)
    exact .more trivial ((ih (x/2) (y/2) (x.testBit 0) r.2 (some (x.testBit 0)::a)
      (some r.1::b)).last trivial)

private theorem reduce_mask (w x : ℕ) : mask w (x % 2^w) = mask w x := by
  apply List.ext_getElem
  · simp [mask]
  · intro j _ _
    simp [mask,Nat.testBit_mod_two_pow]

private theorem add_rows (i : List Bool) (w n : ℕ) (x y : Fin n → ℕ) (a b : Track) :
    Path updateStep Update.live
      (.add i false false (row w (List.ofFn x)) (row w (List.ofFn y)) a b)
      (2*(n*(w+1))+1)
      (.back i a b (row w (List.ofFn x))
        (row w (List.ofFn fun j => (2*x j % 2^w + y j) % 2^w))) := by
  induction n generalizing a b with
  | zero => rw [Nat.zero_mul,Nat.mul_zero]; exact .more trivial (.nil _)
  | succ n ih =>
    have r := add_record i _ _ _ (ih (fun j => x j.succ) (fun j => y j.succ))
      w (x 0) (y 0) false false a b
    have eq : mask w ((2*x 0 % 2^w + y 0) % 2^w) = mask w (total (x 0) (y 0) false false) := by
      rw [Nat.mod_add_mod,reduce_mask]
      simp [total]
    have cons (v : ℕ) (vs : List ℕ) : row w (v::vs) = record (mask w v) ++ row w vs := rfl
    simp only [List.ofFn_succ,cons,eq,show 2*((n+1)*(w+1))+1 = 2*(n*(w+1))+1 + 2*(w+1) by ring]
    exact r

def updateTime (m w : ℕ) := translateTime m w + 1 + (2*(2^m*(w+1))+1) + 1

/-- Complete bit-tape refinement of `updateBank` for arbitrary banks,
    including truncation, not just the non-wrapping reachable banks.
    Both the original and the index are preserved at home. -/
theorem updateBank_run (w : ℕ) (a : Vector ℕ (2^m)) (i : Fin (2^m)) :
    let s := row w (List.ofFn fun j : Fin (2^m) => a[j.val])
    Path updateStep Update.live (.perm (.copy (mask m i.val) s [])) (updateTime m w)
      (.halt (mask m i.val) s (row w (List.ofFn fun j : Fin (2^m) => (updateBank w a i)[j.val]))) := by
  let x := fun j : Fin (2^m) => a[j.val]
  have p : Path updateStep Update.live _ _ _ :=
    (xorRow_run w i x).lift .perm (by
      intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have q := add_rows (mask m i.val) w (2^m) x (fun j => x (join i j)) [] []
  simp only [updateBank,Vector.getElem_ofFn]
  exact ((p.last trivial).trans q).last trivial

theorem updateTime_eq (m w : ℕ) :
    updateTime m w = (2*m+4)*(2^m*(w+1)) + 4*m + 7 := by
  unfold updateTime translateTime passTime
  ring

/-- Direct replacement for the indexed `step` calls of `BitTime.machine`.
    This boundary is *after* selection: its index is supplied, not sought. -/
theorem machine_update (m k t : ℕ) :
    let a := (BitTime.machine m k t).1
    let i := (BitTime.select a).1
    let s := row (2*k+1) (List.ofFn fun j : Fin (2^m) => (BitTime.values a)[j.val])
    Path updateStep Update.live (.perm (.copy (mask m i.val) s [])) (updateTime m (2*k+1))
      (.halt (mask m i.val) s (row (2*k+1) (List.ofFn fun j : Fin (2^m) =>
        (BitTime.values (BitTime.machine m k (t+1)).1)[j.val]))) := by
  let a := (BitTime.machine m k t).1
  have next : BitTime.values (BitTime.machine m k (t+1)).1 =
      updateBank (2*k+1) (BitTime.values a) (BitTime.select a).1 := by
    apply Vector.ext
    intro j hj
    rw [BitTime.machine]
    simp only [BitTime.values,Vector.getElem_map,Vector.getElem_ofFn]
    exact (BitTime.step_spec a (BitTime.select a).1 ⟨j,hj⟩).1
  rw [next]
  exact updateBank_run _ _ _

/-- The sum of these update clocks only. Selection, initialization and
    history storage are separate operations. -/
theorem updates_budget {N : ℕ} (large : 16 ≤ depth N) :
    groups N * updateTime (labels N) (2*groups N+1) ≤
      2^29 * N^8 * (Nat.log 2 N+1)^3 := by
  let d := Nat.log 2 N+1
  have pd : 1 ≤ d := Nat.succ_pos _
  obtain ⟨size,width,_⟩ := bit_scale large
  have bound : labels N ≤ 8*d := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
  have factor : 2*labels N+4 ≤ 20*d := by omega
  have bits : 2*groups N+1+1 ≤ 4098*d := by omega
  have tiny : 4*labels N+7 ≤ 39 * N^8 * d^2 := by
    have pos : 1 ≤ N^8 := (by have := Nat.two_pow_pos (labels N); omega)
    have one := Nat.mul_le_mul pos (Nat.le_self_pow (by decide : 2 ≠ 0) d)
    rw [Nat.one_mul] at one
    rw [Nat.mul_assoc]
    omega
  rw [updateTime_eq,Nat.add_assoc _ (4*labels N)]
  refine (Nat.mul_le_mul width (Nat.add_le_add
    (Nat.mul_le_mul factor (Nat.mul_le_mul size bits)) tiny)).trans ?_
  calc
    _ = (2048*(20*2*4098+39)) * N^8 * d^3 := by unfold d; ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

#check machine_update
#print axioms machine_update
#check updates_budget
#print axioms updates_budget
#check updateBank_run
#print axioms updateBank_run
#check updateTime_eq
#print axioms updateTime_eq
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
