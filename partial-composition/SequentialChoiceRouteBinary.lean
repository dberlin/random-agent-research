module
public import SequentialChoiceRouteFrame
public import SequentialChoiceReadBinary

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
open BitTime LocalRead
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
open BitTime.Addresses.StageSynthesis.IndexConversion (flatBits index)
variable {N : ℕ}

/-- The program initially sees the binary size, the raw index, and the
    fixed wiring for N. No input-dependent layout or data is preloaded. -/
inductive PC where
  | frame (src : List Bool) (pc : Frame)
  | route (src : List Bool) (pc : Router)
  | decode (pc : FramedPC)

def PC.live : PC → Prop
  | .frame _ (.reject ..) => False
  | .decode pc => pc.live
  | _ => True

def step : PC → PC
  | .frame n (.halt w xs) => .route n (.copy w xs [] .nil)
  | .frame n pc => .frame n (frameStep pc)
  | .route n (.halt seed fields) => .decode (.prepare seed fields (.copy (.go n [])))
  | .route n pc => .route n (routeStep pc)
  | .decode pc => .decode (framedStep pc)

def start (N : ℕ) (xs : List Bool) : PC :=
  .frame (mask (Nat.log 2 N+1) N) (.go (wires N (plan N)) [] xs [])

def stop (N : ℕ) (ys : List Bool) : PC :=
  let d := Nat.log 2 N+1
  .decode (.decode (mask d N) (mask d d) (decoded N d ys))

def ticks (N : ℕ) := routeTime N (plan N)+2+1+routeTime N (plan N)+1+framedTime N

private theorem frame_lift (src : List Bool) (p : Frame) (live : p.live) :
    PC.live (.frame src p) ∧ step (.frame src p) = .frame src (frameStep p) := by
  cases p <;> first | exact ⟨trivial,rfl⟩ | exact live.elim

/-- The exact ordered output, including leading zeroes of every word.
    This combines the physical framing, routing, sizing, sweep, directory,
    expansion and serialization paths. The fixed wiring is not synthesized
    by this path. -/
theorem binary_run (large : 16 ≤ depth N) (xs : List Bool) (h : xs.length = indexBits N (plan N)) :
    let d := Nat.log 2 N+1
    let z := emitTerm N large (index N xs h)
    let out := z.1 :: flatBits d z.2.1.toList
    Path step PC.live (start N xs) (ticks N) (stop N out) ∧ ¬ PC.live (stop N out) ∧
      ticks N ≤ 2^36*N^8*d^3 := by
  let d := Nat.log 2 N+1
  let src := mask d N
  have p := (frame_ok N (plan N) xs h).lift (PC.frame src) (frame_lift src)
  have q : Path step PC.live _ _ _ := (route_compiled large xs h).lift (.route src)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  obtain ⟨last,cost⟩ := framed_binary large xs h
  have r : Path step PC.live _ _ _ := last.lift .decode (by intro pc live; exact ⟨live,rfl⟩)
  refine ⟨(((p.last trivial).trans q).last trivial).trans r,fun e => e,?_⟩
  have dir := route_budget large
  have np : 1 ≤ N := (by decide : 1 ≤ 2^51).trans (base_size large)
  have extra : N ≤ N^8*d^3 := (Nat.le_self_pow (by decide : 8 ≠ 0) N).trans
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  change framedTime N ≤ 2^35*N^8*d^3 at cost
  change ticks N ≤ 2^36*N^8*d^3
  rw [Nat.mul_assoc (2^35)] at cost
  rw [ticks,Nat.mul_assoc (2^36)]
  omega

/-- Always terminal, with all residual tapes explicit even for a very
    long ill-framed index. The expensive sweep has not yet started. -/
theorem binary_reject (large : 16 ≤ depth N) (xs : List Bool) (h : xs.length ≠ indexBits N (plan N)) :
    ∃ t ≤ 88*N+2, ∃ w r s d,
      let endPC := PC.frame (mask (Nat.log 2 N+1) N) (.reject w r s d)
      Path step PC.live (start N xs) t endPC ∧ ¬ PC.live endPC := by
  obtain ⟨t,le,w,r,s,d,p⟩ := frame_bad N (plan N) xs h
  have count := (wiring_spec N (plan N)).2
  have charge := route_budget large
  let src := mask (Nat.log 2 N+1) N
  exact ⟨t,by omega,w,r,s,d,p.lift (PC.frame src) (frame_lift src),fun e => e⟩

#check binary_run
#print axioms binary_run
#check binary_reject
#print axioms binary_reject
end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing
