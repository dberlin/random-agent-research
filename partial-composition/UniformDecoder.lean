module
public import UniformWires

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion (index flatBits covers)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- A single controller, with no N-dependent instructions. Its only
    inputs are the canonical low-first binary size and the high-first
    index stream. During synthesis the latter is left untouched. -/
inductive Machine where
  | size (xs : List Bool) (pc : HeaderPC)
  | schedule (src xs : List Bool) (k r : ℕ) (pc : PlanPC)
  | write (src xs : List Bool) (pc : Writer)
  | drain (src xs : List Bool) (o : List Wire) (a k r p d w u : ℕ)
  | run (pc : Routing.PC)

def Machine.live : Machine → Prop
  | .run pc => pc.live
  | _ => True

def tick : Machine → Machine
  | .size xs (.done src a k r B e) => .schedule src xs k r (.fuel a B e 4)
  | .size xs pc => .size xs (headerStep pc)
  | .schedule src xs k r (.spend a (.done tape)) => .write src xs (.read a k r 1 0 0 23 tape [])
  | .schedule src xs k r pc => .schedule src xs k r (planStep pc)
  | .write src xs (.read a k r p d w u [] o) => .drain src xs o a k r p d w u
  | .write src xs pc => .write src xs (writeStep pc)
  | .drain src xs o 0 0 0 0 0 0 0 => .run (.frame src (.go o [] xs []))
  | .drain src xs o a k r p d w u => .drain src xs o (a-1) (k-1) (r-1) (p-1) (d-1) (w-1) (u-1)
  | .run pc => .run (Routing.step pc)

def boot (src xs : List Bool) : Machine := .size xs (.init (.copy (.go src [])))

def binary (N : ℕ) := mask (Nat.log 2 N+1) N

private theorem drain_run (src xs : List Bool) (o : List Wire) (b a k r p d w u : ℕ)
    (ha : a ≤ b) (hk : k ≤ b) (hr : r ≤ b) (hp : p ≤ b) (hd : d ≤ b) (hw : w ≤ b) (hu : u ≤ b) :
    Within tick Machine.live (.drain src xs o a k r p d w u) (b+1)
      (.run (.frame src (.go o [] xs []))) := by
  induction b generalizing a k r p d w u with
  | zero =>
    simp only [Nat.le_zero] at ha hk hr hp hd hw hu
    subst a k r p d w u
    exact ⟨1,le_rfl,.more trivial (.nil _)⟩
  | succ b ih =>
    obtain ⟨m,l,z⟩ := ih (a-1) (k-1) (r-1) (p-1) (d-1) (w-1) (u-1)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    by_cases all : a=0 ∧ k=0 ∧ r=0 ∧ p=0 ∧ d=0 ∧ w=0 ∧ u=0
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ := all
      exact ⟨1,by omega,.more trivial (.nil _)⟩
    · have eq : tick (.drain src xs o a k r p d w u) =
          .drain src xs o (a-1) (k-1) (r-1) (p-1) (d-1) (w-1) (u-1) := by
        cases a <;> try rfl
        cases k <;> try rfl
        cases r <;> try rfl
        cases p <;> try rfl
        cases d <;> try rfl
        cases w <;> try rfl
        cases u <;> try rfl
        exact (all ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩).elim
      refine ⟨m+1,by omega,.more trivial ?_⟩
      rw [eq]
      exact z

private theorem schedule_lift (src xs : List Bool) (k r : ℕ) (pc : PlanPC) (h : pc.live) :
    Machine.live (.schedule src xs k r pc) ∧
      tick (.schedule src xs k r pc) = .schedule src xs k r (planStep pc) := by
  cases pc with
  | fuel | find => exact ⟨trivial,rfl⟩
  | spend a pc => cases pc <;> first | exact ⟨trivial,rfl⟩ | exact h.elim

private theorem write_lift (src xs : List Bool) (pc : Writer) (h : pc.live) :
    Machine.live (.write src xs pc) ∧ tick (.write src xs pc) = .write src xs (writeStep pc) := by
  cases pc with
  | read a k r p d w u tape o => cases tape <;> first | exact ⟨trivial,rfl⟩ | exact h.elim
  | _ => exact ⟨trivial,rfl⟩

private theorem remaining_width {l : List ℕ} (fit : Fits N l) (sz : 2^51 ≤ N)
    (b : budget N ≤ N) : weightBits (bits N) l ≤ 4*N := by
  cases l with
  | nil => rw [weightBits]; omega
  | cons t l =>
    have ht := fit.tail.2
    unfold Fits at fit
    rw [weightBits]; omega

/-- All N-dependent control information in the old initial state has
    actually been written, and the unary scratch counters emptied. -/
theorem synthesis_run (large : 16 ≤ depth N) (xs : List Bool) :
    Within tick Machine.live (boot (binary N) xs) (4096*N^2) (.run (Routing.start N xs)) := by
  let src := binary N
  let k := groups N
  let r := k-labels N
  let l := plan N
  obtain ⟨header,cost⟩ := header_run large
  have head : Path tick Machine.live _ _ _ := header.lift (.size xs)
    (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  obtain ⟨m,hm,stages⟩ := plan_run large
  have sched := stages.lift (Machine.schedule src xs k r) (schedule_lift src xs k r)
  have writer := (write_run N l []).lift (Machine.write src xs) (write_lift src xs)
  have init : ready N [] (pack l []) = .read (bits N) k r 1 0 0 23 (pack l []) [] := by
    simp [ready,degreeBits,weightBits,wires,k,r]
  rw [init] at writer
  have sz := base_size large
  have kn : k ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans (scale large).1
  have ak : bits N ≤ k := Nat.lt_two_pow_self.le
  have count : k^l.length ≤ N := (bit_scale large).2.2
  have b : budget N ≤ N := (Nat.sub_le _ _).trans (Nat.log_le_self _ _)
  have fit : Fits N l := (plan_spec large).2.2.2.2.2.1.le
  have deg : degreeBits N l ≤ N := le_trans fit b
  have width := remaining_width fit sz b
  obtain ⟨j,hj,last⟩ := drain_run src xs (wires N l) (4*N) (bits N) k r (k^l.length)
    (degreeBits N l) (weightBits (bits N) l) 23 (by omega) (by omega) (by unfold r; omega)
    (by omega) (by omega) width (by omega)
  have beginPath := ((head.last trivial).trans sched).last trivial
  refine ⟨_,?_,((beginPath.trans writer).last trivial).trans last⟩
  have h1 := setup_bound large
  have h2 : writeTime N l ≤ 256*N^2 := write_bound large
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  omega

/-- Polynomial bit time for a fully uniform indexed term. No directory,
    sizing template, stage schedule, index length or wiring is an input.
    The displayed result is the actual serialized bit tape. -/
theorem uniform_run (large : 16 ≤ depth N) (xs : List Bool) (h : xs.length = indexBits N (plan N)) :
    let d := Nat.log 2 N+1
    let z := emitTerm N large (index N xs h)
    let out := z.1 :: flatBits d z.2.1.toList
    Within tick Machine.live (boot (binary N) xs) (2^37*N^8*d^3) (.run (Routing.stop N out)) ∧
      ¬ Machine.live (.run (Routing.stop N out)) := by
  obtain ⟨p,done,cost⟩ := Routing.binary_run large xs h
  have a := synthesis_run large xs
  have q : Path tick Machine.live _ _ _ := p.lift .run (by intro pc live; exact ⟨live,rfl⟩)
  refine ⟨(a.trans ⟨_,le_rfl,q⟩).mono ?_,done⟩
  have sz := base_size large
  have ord : N^2 ≤ N^8*(Nat.log 2 N+1)^3 := (Nat.pow_le_pow_right (by omega : 0 < N)
    (by decide : 2 ≤ 8)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
  rw [Nat.mul_assoc (2^36)] at cost
  rw [Nat.mul_assoc (2^37)]
  omega

/-- Even an arbitrary overlong stream is rejected before the sweep,
    with the cost of generating the length template included. -/
theorem uniform_reject (large : 16 ≤ depth N) (xs : List Bool) (h : xs.length ≠ indexBits N (plan N)) :
    ∃ w r s d,
      let bad := Machine.run (.frame (binary N) (.reject w r s d))
      Within tick Machine.live (boot (binary N) xs) (8192*N^2) bad ∧ ¬ Machine.live bad := by
  obtain ⟨t,ht,w,r,s,d,p,halt⟩ := Routing.binary_reject large xs h
  have q : Path tick Machine.live _ _ _ := p.lift .run (by intro pc live; exact ⟨live,rfl⟩)
  refine ⟨w,r,s,d,((synthesis_run large xs).trans ⟨t,le_rfl,q⟩).mono ?_,halt⟩
  have := Nat.le_self_pow (by decide : 2 ≠ 0) N
  have := base_size large
  omega

/-- Every retained occurrence has an input stream, including rank zero.
    Only input and output encodings, not machine control, mention N. -/
theorem every_term (large : 16 ≤ depth N) (i : Fin (termCount N (plan N))) :
    let d := Nat.log 2 N+1
    let z := emitTerm N large i
    let out := z.1 :: flatBits d z.2.1.toList
    ∃ (xs : List Bool) (h : xs.length = indexBits N (plan N)), index N xs h = i ∧
      Within tick Machine.live (boot (binary N) xs) (2^37*N^8*d^3) (.run (Routing.stop N out)) ∧
      ¬ Machine.live (.run (Routing.stop N out)) := by
  obtain ⟨xs,h,rfl⟩ := covers i
  exact ⟨xs,h,rfl,uniform_run large xs h⟩

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
