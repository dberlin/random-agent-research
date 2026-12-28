module
public import UniformSpend

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)

/- r is the deficit at the maximum, s is the surplus over all fours.
   Decrementing both during the same traversal of a avoids multiplication
   by the trial length. The first zero deficit is the stopping test. -/
inductive Seek where
  | copy (f a b r s : ℕ)
  | charge (f j a h t r s : ℕ)
  | test (f j a t r s : ℕ)
  | triple (f j a t b r s : ℕ)
  | half (f j a b u r s : ℕ)
  | clean (f j a t r s : ℕ)
  | done (a j s : ℕ)

def Seek.live : Seek → Prop
  | .done .. => False
  | _ => True

def seekStep : Seek → Seek
  | .copy f a (b+1) r s => .copy f a b (r+1) (s+1)
  | .copy f a 0 r s => .charge f 0 a 0 4 (r-4) (s-4)
  | .charge f j (a+1) h t r s => .charge f j a (h+1) t (r-1) (s-1)
  | .charge f j 0 h t r s => .test f j h t r s
  | .test 0 j a t r s => .clean 0 j a t r s
  | .test (f+1) j a t 0 s => .clean (f+1) j a t 0 s
  | .test (f+1) j a t (r+1) s => .triple f (j+1) a t 0 (r+1) (s-4)
  | .triple f j a (t+1) b r s => .triple f j a t (b+3) r s
  | .triple f j a 0 b r s => .half f j a (b-1) 0 r s
  | .half f j a (b+2) u r s => .half f j a b (u+1) (r-1) s
  | .half f j a _ u r s => .charge f j a 0 u r s
  | .clean (f+1) j a t r s => .clean f j a t r s
  | .clean 0 j a (t+1) r s => .clean 0 j a t r s
  | .clean 0 j a 0 (r+1) s => .clean 0 j a 0 r s
  | .clean 0 j a 0 0 s => .done a j s
  | .done a j s => .done a j s

private theorem copy_run (f a b r s : ℕ) :
    Path seekStep Seek.live (.copy f a b r s) (b+1) (.charge f 0 a 0 4 (r+b-4) (s+b-4)) := by
  induction b generalizing r s with
  | zero => exact .more trivial (.nil _)
  | succ b ih =>
    rw [show r+(b+1) = r+1+b by omega,show s+(b+1) = s+1+b by omega]
    exact .more trivial (ih (r+1) (s+1))

private theorem charge_run (f j a h t r s : ℕ) :
    Path seekStep Seek.live (.charge f j a h t r s) (a+1) (.test f j (h+a) t (r-a) (s-a)) := by
  induction a generalizing h r s with
  | zero => exact .more trivial (.nil _)
  | succ a ih =>
    rw [show h+(a+1) = h+1+a by omega,show r-(a+1) = r-1-a by omega,
      show s-(a+1) = s-1-a by omega]
    exact .more trivial (ih (h+1) (r-1) (s-1))

private theorem grow_run (f j a t b r s : ℕ) :
    Path seekStep Seek.live (.triple f j a t b r s) (t+1) (.half f j a (b+3*t-1) 0 r s) := by
  induction t generalizing b with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact .more trivial (.nil _)
  | succ t ih => rw [show b+3*(t+1) = b+3+3*t by omega]; exact .more trivial (ih (b+3))

private theorem reduce_run (f j a b u r s : ℕ) :
    Path seekStep Seek.live (.half f j a b u r s) (b/2+1)
      (.charge f j a 0 (u+b/2) (r-b/2) s) := by
  induction b using Nat.twoStepInduction generalizing u r with
  | zero => exact .more trivial (.nil _)
  | one => exact .more trivial (.nil _)
  | more b ih _ =>
    rw [show (b+2)/2+1 = b/2+1+1 by omega,show u+(b+2)/2 = u+1+b/2 by omega,
      show r-(b+2)/2 = r-1-b/2 by omega]
    exact .more trivial (ih (u+1) (r-1))

private theorem clean_run (f j a t r s : ℕ) :
    Path seekStep Seek.live (.clean f j a t r s) (r+t+f+1) (.done a j s) := by
  induction f with
  | succ f ih => exact .more trivial ih
  | zero =>
    induction t with
    | succ t ih => exact .more trivial ih
    | zero =>
      induction r with
      | zero => exact .more trivial (.nil _)
      | succ r ih => exact .more trivial ih

def surplus (B a j : ℕ) := B-(j+1)*(a+4)

def roundPrice (B a : ℕ) := 5*B+a+12

private theorem trial (B a f j t c : ℕ) (ht : t ≤ 2*B+4) (tc : t ≤ c) :
    let n := plan.seek a B f j t c
    Within seekStep Seek.live (.test f j a t (B-c) (surplus B a j))
      ((f+1)*roundPrice B a) (.done a n (surplus B a n)) := by
  induction f generalizing j t c with
  | zero =>
    rw [plan.seek,Nat.one_mul]
    refine ⟨_,?_,.more trivial (clean_run 0 j a t (B-c) (surplus B a j))⟩
    unfold roundPrice; omega
  | succ f ih =>
    rw [plan.seek,Nat.succ_mul (f+1)]
    by_cases stop : B ≤ c
    · rw [ite_eq_left stop,Nat.sub_eq_zero_of_le stop]
      have fee := Nat.le_mul_of_pos_right (f+1) (show 0 < roundPrice B a by unfold roundPrice; omega)
      refine ⟨_,?_,.more trivial (clean_run (f+1) j a t 0 (surplus B a j))⟩
      unfold roundPrice at *; omega
    · rw [ite_eq_right stop]
      let u := (3*t-1)/2
      let s := surplus B a j
      have p := grow_run f (j+1) a t 0 (B-c) (s-4)
      have q := reduce_run f (j+1) a (3*t-1) 0 (B-c) (s-4)
      have r := charge_run f (j+1) a 0 u (B-c-u) (s-4)
      rw [Nat.zero_add] at p q r
      have first : Path seekStep Seek.live (.test (f+1) j a t (B-c) s) 1
          (.triple f (j+1) a t 0 (B-c) (s-4)) := by
        cases h : B-c with
        | zero => omega
        | succ => exact .more trivial (.nil _)
      have next : s-4-a = surplus B a (j+1) := by
        unfold s surplus; rw [Nat.succ_mul (j+1)]; omega
      rw [show B-c-u-a = B-(c+a+u) by omega,next] at r
      have hu : u ≤ 2*B+4 := by unfold u; omega
      obtain ⟨m,l,z⟩ := ih (j+1) u (c+a+u) hu (by omega)
      refine ⟨_,?_,(((first.trans p).trans q).trans r).trans z⟩
      change 1+(t+1)+(u+1)+(a+1)+m ≤ _
      unfold roundPrice at *; omega

def seekPrice (B a f : ℕ) := B+1+(a+1)+(f+1)*roundPrice B a

theorem seek_run (B a f : ℕ) :
    let n := plan.seek a B f 0 4 (a+4)
    Within seekStep Seek.live (.copy f a B 0 0) (seekPrice B a f) (.done a n (surplus B a n)) := by
  have p := copy_run f a B 0 0
  have q := charge_run f 0 a 0 4 (B-4) (B-4)
  simp only [Nat.zero_add] at p q
  rw [show B-4-a = B-(a+4) by omega] at q
  have e : surplus B a 0 = B-(a+4) := by simp [surplus]
  obtain ⟨m,l,z⟩ := trial B a f 0 4 (a+4) (by omega) (by omega)
  rw [e] at z
  refine ⟨_,?_,(p.trans q).trans z⟩
  unfold seekPrice; omega

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
