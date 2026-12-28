module
public import UniformPlan

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- Build k by repeated doubling, saving one unary mark per exponent
    bit. On the final pass simultaneously restore k and compute k-m. -/
inductive GroupsPC where
  | next (m i : List Bool) (a k : ℕ)
  | twice (m i : List Bool) (a k h : ℕ)
  | rank (m : List Bool) (a k h r : ℕ)
  | done (a k r : ℕ)

def GroupsPC.live : GroupsPC → Prop
  | .done .. => False
  | _ => True

def groupsStep : GroupsPC → GroupsPC
  | .next m [] a k => .rank m a k 0 0
  | .next m (_::i) a k => .twice m i (a+1) k 0
  | .twice m i a (k+1) h => .twice m i a k (h+2)
  | .twice m i a 0 h => .next m i a h
  | .rank (_::m) a (k+1) h r => .rank m a k (h+1) r
  | .rank [] a (k+1) h r => .rank [] a k (h+1) (r+1)
  | .rank [] a 0 h r => .done a h r
  | pc => pc

private theorem twice_run (m i : List Bool) (a k h : ℕ) :
    Path groupsStep GroupsPC.live (.twice m i a k h) (k+1) (.next m i a (h+2*k)) := by
  induction k generalizing h with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact .more trivial (.nil _)
  | succ k ih => rw [show h+2*(k+1) = h+2+2*k by omega]; exact .more trivial (ih (h+2))

private theorem next_run (m i : List Bool) (a k : ℕ) :
    Path groupsStep GroupsPC.live (.next m i a k) (2*i.length+(2^i.length*k-k)+1)
      (.rank m (a+i.length) (2^i.length*k) 0 0) := by
  induction i generalizing a k with
  | nil => simp only [List.length_nil,pow_zero,one_mul,Nat.sub_self,Nat.add_zero,Nat.mul_zero]
           exact .more trivial (.nil _)
  | cons b i ih =>
    have p := twice_run m i (a+1) k 0
    rw [Nat.zero_add] at p
    have q := ih (a+1) (2*k)
    have lo : 2*k ≤ 2^i.length*(2*k) := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    rw [List.length_cons,pow_succ,Nat.mul_assoc,show a+(i.length+1) = a+1+i.length by omega,
      show 2*(i.length+1)+(2^i.length*(2*k)-k)+1 =
        k+1+(2*i.length+(2^i.length*(2*k)-2*k)+1)+1 by omega]
    exact .more trivial (p.trans q)

private theorem rank_run (m : List Bool) (a k h r : ℕ) (fit : m.length ≤ k) :
    Path groupsStep GroupsPC.live (.rank m a k h r) (k+1) (.done a (h+k) (r+(k-m.length))) := by
  induction k generalizing m h r with
  | zero =>
    have e : m = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst m; exact .more trivial (.nil _)
  | succ k ih =>
    rw [show h+(k+1) = h+1+k by omega]
    cases m with
    | nil =>
      rw [List.length_nil,Nat.sub_zero,show r+(k+1) = r+1+k by omega]
      exact .more trivial (ih [] (h+1) (r+1) (Nat.zero_le _))
    | cons b m =>
      rw [List.length_cons,Nat.succ_sub_succ_eq_sub]
      exact .more trivial (ih m (h+1) r (Nat.le_of_succ_le_succ fit))

def groupsTime (a k : ℕ) := 2*a+(k-1)+1+(k+1)

theorem groups_run (large : 16 ≤ depth N) :
    Path groupsStep GroupsPC.live
      (.next (List.replicate (labels N) false) (List.replicate (bits N) false) 0 1)
      (groupsTime (bits N) (groups N)) (.done (bits N) (groups N) (groups N-labels N)) := by
  let m := List.replicate (labels N) false
  have p := next_run m (List.replicate (bits N) false) 0 1
  simp only [List.length_replicate,Nat.zero_add,Nat.mul_one] at p
  have q := rank_run m (bits N) (groups N) 0 0 (by rw [List.length_replicate]; exact (valid large).le)
  simp only [m,List.length_replicate,Nat.zero_add] at q
  exact p.trans q

/-- The size tape alone generates all parameters. Pass over the output
    template to obtain a unary copy of d while preparing its binary count;
    log_run computes ceil(log₂ d), including the exact-power case. -/
inductive HeaderPC where
  | init (pc : Templates)
  | groups (src z : List Bool) (pc : GroupsPC)
  | width (src : List Bool) (a k r : ℕ) (z left : List Bool) (marks : List Unit) (d : ℕ)
  | count (src : List Bool) (a k r B : ℕ) (pc : CountUp)
  | logarithm (src : List Bool) (a k r B : ℕ) (pc : RoundLog)
  | load (src : List Bool) (a k r B : ℕ) (u : List Unit) (e : ℕ)
  | done (src : List Bool) (a k r B e : ℕ)

def HeaderPC.live : HeaderPC → Prop
  | .done .. => False
  | _ => True

def headerStep : HeaderPC → HeaderPC
  | .init (.halt src m i z) => .groups src z (.next m i 0 1)
  | .init pc => .init (templateStep pc)
  | .groups src z (.done a k r) => .width src a k r z [] [] 0
  | .groups src z pc => .groups src z (groupsStep pc)
  | .width src a k r (_::z) l u d => .width src a k r z (false::l) (()::u) (d+1)
  | .width src a k r [] l u d => .count src a k r (d-68) (.next u l)
  | .count src a k r B (.halt d) => .logarithm src a k r B (.go true d [])
  | .count src a k r B pc => .count src a k r B (countStep pc)
  | .logarithm src a k r B (.halt u) => .load src a k r B u 0
  | .logarithm src a k r B pc => .logarithm src a k r B (logStep pc)
  | .load src a k r B (_::u) e => .load src a k r B u (e+1)
  | .load src a k r B [] e => .done src a k r B (e-1)
  | .done src a k r B e => .done src a k r B e

private theorem width_run (src : List Bool) (a k r : ℕ) (z l : List Bool) (u : List Unit) (d : ℕ) :
    Path headerStep HeaderPC.live (.width src a k r z l u d) (z.length+1)
      (.count src a k r (d+z.length-68)
        (.next (List.replicate z.length () ++ u) (List.replicate z.length false ++ l))) := by
  induction z generalizing l u d with
  | nil => exact .more trivial (.nil _)
  | cons b z ih =>
    rw [List.length_cons,show d+(z.length+1) = d+1+z.length by omega,
      List.replicate_add,List.replicate_add,List.append_assoc,List.append_assoc]
    exact .more trivial (ih (false::l) (()::u) (d+1))

private theorem load_run (src : List Bool) (a k r B : ℕ) (u : List Unit) (e : ℕ) :
    Path headerStep HeaderPC.live (.load src a k r B u e) (u.length+1)
      (.done src a k r B (e+u.length-1)) := by
  induction u generalizing e with
  | nil => exact .more trivial (.nil _)
  | cons b u ih =>
    rw [List.length_cons,show e+(u.length+1) = e+1+u.length by omega]
    exact .more trivial (ih (e+1))

def headerTime (N : ℕ) :=
  let d := Nat.log 2 N+1
  templateTime d (labels N) (bits N)+1+groupsTime (bits N) (groups N)+1+(d+1)+
    (d*(2*d+3)+1)+1+(2*d+2)+1+(Nat.clog 2 d+1)

theorem header_run (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    let src := mask d N
    Path headerStep HeaderPC.live (.init (.copy (.go src []))) (headerTime N)
      (.done src (bits N) (groups N) (groups N-labels N) (d-68) (Nat.clog 2 d-1)) ∧
    headerTime N ≤ 2048*N^2 := by
  let d := Nat.log 2 N+1
  let src := mask d N
  let z := List.replicate d false
  let a := bits N
  let k := groups N
  let r := k-labels N
  obtain ⟨prev,cost⟩ := templates_run large
  have p : Path headerStep HeaderPC.live _ _ _ := prev.lift .init
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have q : Path headerStep HeaderPC.live _ _ _ := (groups_run large).lift (.groups src z)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have s := width_run src a k r z [] [] 0
  simp only [z,List.length_replicate,Nat.zero_add,List.append_nil] at s
  have v : Path headerStep HeaderPC.live _ _ _ := (count_run d d).lift (.count src a k r (d-68))
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have pos : 0 < d := Nat.succ_pos _
  have w : Path headerStep HeaderPC.live _ _ _ := (log_run pos (show d < 2^d from Nat.lt_two_pow_self)).lift
    (.logarithm src a k r (d-68))
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  have t := load_run src a k r (d-68) (List.replicate (Nat.clog 2 d) ()) 0
  rw [List.length_replicate,Nat.zero_add] at t
  constructor
  · have beginPath := (((p.last trivial).trans q).last trivial).trans s
    exact ((((beginPath.trans v).last trivial).trans w).last trivial).trans t
  · have sz := base_size large
    have dn : d ≤ N := Nat.log_lt_self 2 (by omega)
    have kg : k ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
    have ak : a ≤ k := Nat.lt_two_pow_self.le
    have e : Nat.clog 2 d ≤ d := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
    have sq := Nat.pow_le_pow_left dn 2
    have := Nat.le_self_pow (by decide : 2 ≠ 0) N
    change templateTime d (labels N) a ≤ 1024*d^2 at cost
    change templateTime d (labels N) a+1+groupsTime a k+1+(d+1)+(d*(2*d+3)+1)+1+
      (2*d+2)+1+(Nat.clog 2 d+1) ≤ _
    rw [groupsTime,show d*(2*d+3) = 2*d^2+3*d by ring]; omega

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
