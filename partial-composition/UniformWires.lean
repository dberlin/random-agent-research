module
public import UniformLayer

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open LocalRead
variable {N : ℕ} {l : List ℕ}

/- Consume the chronological stack, maintaining the occurrence count p,
   degree exponent d and slot width w. Reading t adds t marks to d and
   two per mark to u, initially 23. After writing the block, discard the
   old slot width, add a to d and form the next width u+4+d. -/
inductive Writer where
  | read (a k r p d w u : ℕ) (xs : List Bool) (o : List Wire)
  | layer (a d : ℕ) (xs : List Bool) (pc : LayerPC)
  | erase (a k r p d w u : ℕ) (xs : List Bool) (o : List Wire)
  | add (a h k r p d u : ℕ) (xs : List Bool) (o : List Wire)
  | restore (a k r p d h w : ℕ) (xs : List Bool) (o : List Wire)

def Writer.live : Writer → Prop
  | .read _ _ _ _ _ _ _ [] _ => False
  | _ => True

def writeStep : Writer → Writer
  | .read a k r p d w u (true::xs) o => .read a k r p (d+1) w (u+2) xs o
  | .read a k r p d w u (false::xs) o => .layer a d xs (.parents p k r w u 0 (.turn::o))
  | .layer a d xs (.done k r w u p o) => .erase a k r p d w u xs o
  | .layer a d xs pc => .layer a d xs (layerStep pc)
  | .erase a k r p d (w+1) u xs o => .erase a k r p d w u xs o
  | .erase a k r p d 0 u xs o => .add a 0 k r p d (u+4) xs o
  | .add (a+1) h k r p d u xs o => .add a (h+1) k r p (d+1) u xs o
  | .add 0 h k r p d u xs o => .restore h k r p d 0 u xs o
  | .restore a k r p (d+1) h w xs o => .restore a k r p d (h+1) (w+1) xs o
  | .restore a k r p 0 h w xs o => .read a k r p h w 23 xs o
  | pc => pc

private theorem read_run (a k r p d w u t : ℕ) (xs : List Bool) (o : List Wire) :
    Path writeStep Writer.live (.read a k r p d w u (List.replicate t true ++ false::xs) o)
      (t+1) (.layer a (d+t) xs (.parents p k r w (u+2*t) 0 (.turn::o))) := by
  induction t generalizing d u with
  | zero => rw [Nat.mul_zero,Nat.add_zero]; exact .more trivial (.nil _)
  | succ t ih =>
    rw [List.replicate_succ,List.cons_append,show d+(t+1) = d+1+t by omega,
      show u+2*(t+1) = u+2+2*t by omega]
    exact .more trivial (ih (d+1) (u+2))

private theorem erase_run (a k r p d w u : ℕ) (xs : List Bool) (o : List Wire) :
    Path writeStep Writer.live (.erase a k r p d w u xs o) (w+1)
      (.add a 0 k r p d (u+4) xs o) := by
  induction w with
  | zero => exact .more trivial (.nil _)
  | succ w ih => exact .more trivial ih

private theorem add_run (a h k r p d u : ℕ) (xs : List Bool) (o : List Wire) :
    Path writeStep Writer.live (.add a h k r p d u xs o) (a+1)
      (.restore (h+a) k r p (d+a) 0 u xs o) := by
  induction a generalizing h d with
  | zero => exact .more trivial (.nil _)
  | succ a ih =>
    rw [show h+(a+1) = h+1+a by omega,show d+(a+1) = d+1+a by omega]
    exact .more trivial (ih (h+1) (d+1))

private theorem restore_run (a k r p d h w : ℕ) (xs : List Bool) (o : List Wire) :
    Path writeStep Writer.live (.restore a k r p d h w xs o) (d+1)
      (.read a k r p (h+d) (w+d) 23 xs o) := by
  induction d generalizing h w with
  | zero => exact .more trivial (.nil _)
  | succ d ih =>
    rw [show h+(d+1) = h+1+d by omega,show w+(d+1) = w+1+d by omega]
    exact .more trivial (ih (h+1) (w+1))

def degreeBits (N : ℕ) (l : List ℕ) := l.length*bits N + l.sum

def ready (N : ℕ) (l : List ℕ) (xs : List Bool) : Writer :=
  .read (bits N) (groups N) (groups N-labels N) (groups N^l.length)
    (degreeBits N l) (weightBits (bits N) l) 23 xs (wires N l)

def stageTime (N t : ℕ) (l : List ℕ) :=
  let k := groups N
  let w := weightBits (bits N) l
  t+1+layerTime (k^l.length) k (k-labels N) w (2*t+23)+1+(w+1)+(bits N+1)+
    (degreeBits N (t::l)+1)

private theorem stage_run (N t : ℕ) (l : List ℕ) (xs : List Bool) :
    Path writeStep Writer.live (ready N l (List.replicate t true ++ false::xs))
      (stageTime N t l) (ready N (t::l) xs) := by
  let a := bits N
  let k := groups N
  let r := k-labels N
  let p := k^l.length
  let d := degreeBits N l
  let w := weightBits a l
  let u := 2*t+23
  let o := wires N (t::l)
  have first := read_run a k r p d w 23 t xs (wires N l)
  rw [Nat.add_comm 23] at first
  have layer : Path writeStep Writer.live _ _ _ := (layer_run N p w u 0 (.turn::wires N l)).lift
    (.layer a (d+t) xs) (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  rw [Nat.zero_add] at layer
  have clear := erase_run a k r (p*k) (d+t) w u xs o
  have more := add_run a 0 k r (p*k) (d+t) (u+4) xs o
  have back := restore_run a k r (p*k) (d+t+a) 0 (u+4) xs o
  rw [Nat.zero_add] at more back
  have deg : degreeBits N (t::l) = d+t+a := by
    unfold d a degreeBits; rw [List.length_cons,List.sum_cons,Nat.succ_mul]; omega
  have wt : weightBits (bits N) (t::l) = u+4+(d+t+a) := by
    rw [← deg,weightBits]; unfold u degreeBits; omega
  have count : groups N^(t::l).length = p*k := by rw [List.length_cons,pow_succ]
  unfold ready
  rw [stageTime,deg,wt,count]
  exact ((((first.trans layer).last trivial).trans clear).trans more).trans back

def writeTime (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | t::l => writeTime N l + stageTime N t l

/-- Exactly the requested tape, in routing order, despite the opposite
    traversal of the expansion history. -/
theorem write_run (N : ℕ) (l : List ℕ) (xs : List Bool) :
    Path writeStep Writer.live (ready N [] (pack l xs)) (writeTime N l) (ready N l xs) := by
  induction l generalizing xs with
  | nil => exact .nil _
  | cons t l ih => exact (ih (List.replicate t true ++ false::xs)).trans (stage_run N t l xs)

private theorem write_cost (large : 16 ≤ depth N) (fit : Fits N l) :
    writeTime N l ≤ routeTime N l + l.length*(8*N) := by
  have sz := base_size large
  have d : budget N ≤ N := (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
  have k : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have a : bits N ≤ N := Nat.lt_two_pow_self.le.trans k
  induction l with
  | nil => simp [writeTime]
  | cons t l ih =>
    obtain ⟨tail,ht⟩ := fit.tail
    have prev := ih tail
    have wt : weightBits (bits N) l ≤ 3*N+27 := by
      cases l with
      | nil => rw [weightBits]; omega
      | cons s l =>
        have hs := tail.tail.2
        unfold Fits at tail
        rw [weightBits]; omega
    have deg : degreeBits N (t::l) ≤ N := le_trans fit d
    have layer := layer_cost N t l
    dsimp only at layer
    rw [writeTime,stageTime,routeTime,List.length_cons,Nat.succ_mul l.length (8*N)]
    omega

theorem write_bound (large : 16 ≤ depth N) : writeTime N (plan N) ≤ 256*N^2 := by
  obtain ⟨_,len,_,_,_,total,_⟩ := plan_spec large
  have sz := base_size large
  have d : depth N ≤ N := (Nat.log_le_self 2 _).trans (Nat.log_le_self 2 N)
  have steps := write_cost large (l:=plan N) total.le
  have time := route_budget large
  have price := Nat.mul_le_mul_right (8*N) (show (plan N).length ≤ 6*N by omega)
  rw [show 6*N*(8*N) = 48*N^2 by ring] at price
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  omega

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
