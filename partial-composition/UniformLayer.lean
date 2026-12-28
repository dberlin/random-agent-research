module
public import UniformHeader

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)

/- Prepend fields in reverse order. Each unary counter is moved to a
   second stack while it controls the writer; exchange their roles when
   the source empties. c counts next-stage parents, one per low field.
   No multiplication, replication, list append or pointer arithmetic is
   performed by the controller. -/
inductive LayerPC where
  | parents (p k r w u c : ℕ) (o : List Wire)
  | slots (p k r w h u c : ℕ) (o : List Wire)
  | ranks (p k r h w u c : ℕ) (o : List Wire)
  | kids (p k h r w u c : ℕ) (o : List Wire)
  | lows (p k h r w u v c : ℕ) (o : List Wire)
  | done (k r w u c : ℕ) (o : List Wire)

def LayerPC.live : LayerPC → Prop
  | .done .. => False
  | _ => True

def layerStep : LayerPC → LayerPC
  | .parents 0 k r w u c o => .done k r w u c o
  | .parents (p+1) k r w u c o => .slots p k r w 0 u c (.mark .slot::o)
  | .slots p k r (w+1) h u c o => .slots p k r w (h+1) u c (.bit .slot::o)
  | .slots p k r 0 h u c o => .ranks p k r 0 h u c (.mark .rank::o)
  | .ranks p k (r+1) h w u c o => .ranks p k r (h+1) w u c (.bit .rank::o)
  | .ranks p k 0 h w u c o => .kids p k 0 h w u c o
  | .kids p (k+1) h r w u c o => .lows p k (h+1) r w u 0 (c+1) (.mark .low::o)
  | .kids p 0 h r w u c o => .parents p h r w u c o
  | .lows p k h r w (u+1) v c o => .lows p k h r w u (v+1) c (.bit .low::o)
  | .lows p k h r w 0 v c o => .kids p k h r w v c o
  | .done k r w u c o => .done k r w u c o

private theorem slots_run (p k r w h u c : ℕ) (o : List Wire) :
    Path layerStep LayerPC.live (.slots p k r w h u c o) (w+1)
      (.ranks p k r 0 (h+w) u c (.mark .rank::(List.replicate w (.bit .slot) ++ o))) := by
  induction w generalizing h o with
  | zero => exact .more trivial (.nil _)
  | succ w ih =>
    rw [show h+(w+1) = h+1+w by omega,List.replicate_add,List.append_assoc]
    exact .more trivial (ih (h+1) (.bit .slot::o))

private theorem ranks_run (p k r h w u c : ℕ) (o : List Wire) :
    Path layerStep LayerPC.live (.ranks p k r h w u c o) (r+1)
      (.kids p k 0 (h+r) w u c (List.replicate r (.bit .rank) ++ o)) := by
  induction r generalizing h o with
  | zero => exact .more trivial (.nil _)
  | succ r ih =>
    rw [show h+(r+1) = h+1+r by omega,List.replicate_add,List.append_assoc]
    exact .more trivial (ih (h+1) (.bit .rank::o))

private theorem lows_run (p k h r w u v c : ℕ) (o : List Wire) :
    Path layerStep LayerPC.live (.lows p k h r w u v c o) (u+1)
      (.kids p k h r w (v+u) c (List.replicate u (.bit .low) ++ o)) := by
  induction u generalizing v o with
  | zero => exact .more trivial (.nil _)
  | succ u ih =>
    rw [show v+(u+1) = v+1+u by omega,List.replicate_add,List.append_assoc]
    exact .more trivial (ih (v+1) (.bit .low::o))

private theorem wire_add (s t : Shape) : wire (s ++ t) = wire s ++ wire t := by
  simp [wire]

private theorem kids_run (p k h r w u c : ℕ) (o : List Wire) :
    Path layerStep LayerPC.live (.kids p k h r w u c o) (k*(u+2)+1)
      (.parents p (h+k) r w u (c+k) (wire (List.replicate k (.low,u)) ++ o)) := by
  induction k generalizing h c o with
  | zero => rw [Nat.zero_mul]; exact .more trivial (.nil _)
  | succ k ih =>
    have a := lows_run p k (h+1) r w u 0 (c+1) (.mark .low::o)
    rw [Nat.zero_add] at a
    have b := ih (h+1) (c+1) (List.replicate u (.bit .low) ++ .mark .low::o)
    rw [Nat.succ_mul,show k*(u+2)+(u+2)+1 = u+1+(k*(u+2)+1)+1 by omega,
      show h+(k+1) = h+1+k by omega,show c+(k+1) = c+1+k by omega,
      List.replicate_add,wire_add,List.append_assoc]
    have one : wire (List.replicate 1 (.low,u)) ++ o = List.replicate u (.bit .low) ++ .mark .low::o := by
      simp [wire,List.append_assoc]
    rw [one]
    exact .more trivial (a.trans b)

private theorem layer_more (N u w p : ℕ) :
    layerShape N u w (p+1) = layerShape N u w p ++ shape N u w := by
  induction p with
  | zero => simp [layerShape]
  | succ p ih =>
    exact (congrArg (shape N u w ++ ·) ih).trans
      (List.append_assoc (shape N u w) (layerShape N u w p) (shape N u w)).symm

def layerTime (p k r w u : ℕ) := p*(w+1+(r+1)+(k*(u+2)+1)+1)+1

/-- One block, starting with the number of old occurrences in p. At
    return the parent count has been replaced by the number of children. -/
theorem layer_run (N p w u c : ℕ) (o : List Wire) :
    let k := groups N
    let r := k-labels N
    Path layerStep LayerPC.live (.parents p k r w u c o) (layerTime p k r w u)
      (.done k r w u (c+p*k) (wire (layerShape N u w p) ++ o)) := by
  intro k r
  induction p generalizing c o with
  | zero => rw [layerTime,Nat.zero_mul,Nat.zero_mul,Nat.add_zero]; exact .more trivial (.nil _)
  | succ p ih =>
    let s := List.replicate w (Wire.bit .slot) ++ .mark .slot::o
    let t := List.replicate r (Wire.bit .rank) ++ .mark .rank::s
    have a := slots_run p k r w 0 u c (.mark .slot::o)
    have b := ranks_run p k r 0 w u c (.mark .rank::s)
    have d := kids_run p k 0 r w u c t
    rw [Nat.zero_add] at a b d
    have eq : wire (shape N u w) ++ o = wire (List.replicate k (.low,u)) ++ t := by
      rw [shape,wire_add,List.append_assoc]
      simp [wire,t,s,List.append_assoc,k,r]
    rw [← eq] at d
    have q := ih (c+k) (wire (shape N u w) ++ o)
    rw [layer_more,wire_add,List.append_assoc,Nat.succ_mul p k,
      show c+(p*k+k) = c+k+p*k by omega,
      show layerTime (p+1) k r w u =
        w+1+(r+1)+(k*(u+2)+1)+layerTime p k r w u+1 by
          unfold layerTime; rw [Nat.succ_mul]; omega]
    exact .more trivial (((a.trans b).trans d).trans q)

/-- The output already pays for the control steps: at most two ticks
    per wire, plus the exit tick. -/
theorem layer_cost (N t : ℕ) (l : List ℕ) :
    let p := groups N ^ l.length
    let k := groups N
    let w := weightBits (bits N) l
    layerTime p k (k-labels N) w (2*t+23) ≤ 2*(LocalRead.block N t l+p*(k+2))+1 := by
  intro p k w
  let u := 2*t+23
  let r := k-labels N
  change p*(w+1+(r+1)+(k*(u+2)+1)+1)+1 ≤ 2*((w+(r+u*k))*p+p*(k+2))+1
  rw [Nat.mul_comm (w+(r+u*k)),← Nat.mul_add p,Nat.mul_left_comm 2 p]
  apply Nat.succ_le_succ
  apply Nat.mul_le_mul_left
  rw [Nat.mul_add k,Nat.mul_comm u k]
  omega

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
