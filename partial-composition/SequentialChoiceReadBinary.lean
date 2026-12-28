module
public import SequentialChoiceReadTemplates
public import SequentialChoiceReadCost

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime LocalRead
open BitTime.Addresses.StageSynthesis.IndexConversion (flatBits read index)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- The reply tapes wait during setup. The PC and its transition do not
    contain a directory, address function, plan, widths or natural-number
    counters. At termination N, its binary length and the directory are
    still available, alongside the final bit string. -/
inductive FramedPC where
  | prepare (seed : Bool) (f : Fields) (pc : Templates)
  | build (seed : Bool) (f : Fields) (m i out : List Bool) (pc : DirectoryBuild)
  | decode (src d : List Bool) (pc : DecodePC)

def FramedPC.live : FramedPC → Prop
  | .decode _ _ pc => pc.live
  | _ => True

def framedStep : FramedPC → FramedPC
  | .prepare c f (.halt n m i t) => .build c f m i t (.sweep (.setup (paramStart n)))
  | .prepare c f pc => .prepare c f (templateStep pc)
  | .build c f m i t (.build src d (.halt dir)) => .decode src d (.eval t (.seed c dir m i f))
  | .build c f m i t pc => .build c f m i t (buildStep pc)
  | .decode src d pc => .decode src d (decodeStep pc)

private theorem lift_build (c : Bool) (f : Fields) (m i t : List Bool) (pc : DirectoryBuild)
    (live : pc.live) : FramedPC.live (.build c f m i t pc) ∧
    framedStep (.build c f m i t pc) = .build c f m i t (buildStep pc) := by
  cases pc with
  | sweep | discard => exact ⟨trivial,rfl⟩
  | build src d pc => cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim

def framedTime (N : ℕ) := templateTime (Nat.log 2 N+1) (labels N) (bits N) + 1 +
  buildTime N + 1 + compiledTime N

/-- One path from the binary size and the ordered field replies. The
    replies are specified by their exact locations in the original binary
    index. Routing the index into these tapes is not charged here. -/
theorem framed_binary (large : 16 ≤ depth N) (xs : List Bool) (h : xs.length = indexBits N (plan N)) :
    let d := Nat.log 2 N+1
    let src := mask d N
    let a := (Addresses.compile N (plan N)).bank
    let b := read xs.reverse.toArray
    let z := emitTerm N large (index N xs h)
    let start := FramedPC.prepare (seedDigit b a) (stageFields b a .nil) (.copy (.go src []))
    let out := z.1 :: flatBits d z.2.1.toList
    Path framedStep FramedPC.live start (framedTime N) (.decode src (mask d d) (decoded N d out)) ∧
    framedTime N ≤ 2^35*N^8*d^3 := by
  let d := Nat.log 2 N+1
  let src := mask d N
  let a := (Addresses.compile N (plan N)).bank
  let b := read xs.reverse.toArray
  let c := seedDigit b a
  let f := stageFields b a .nil
  let m := List.replicate (labels N) false
  let i := mask (bits N) 0
  let t := List.replicate d false
  obtain ⟨pre,cp⟩ := templates_run large
  rw [← zero_mask (bits N)] at pre
  obtain ⟨body,cb⟩ := binary_directory large
  obtain ⟨last,cl⟩ := compiled_run large xs h
  constructor
  · have p : Path framedStep FramedPC.live _ _ _ := pre.lift (.prepare c f)
      (by intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
    have q := body.lift (FramedPC.build c f m i t) (lift_build c f m i t)
    have r : Path framedStep FramedPC.live _ _ _ := last.lift (.decode src (mask d d))
      (by intro pc live; exact ⟨live,rfl⟩)
    exact (((p.last trivial).trans q).last trivial).trans r
  · have dn : 0 < d := Nat.succ_pos _
    have np : 1 ≤ N := (by decide : 1 ≤ 2^51).trans (base_size large)
    have ord : N*d^2 ≤ N^8*d^3 := Nat.mul_le_mul (Nat.le_self_pow (by decide) N)
      (Nat.pow_le_pow_right dn (by decide))
    have sm := Nat.le_mul_of_pos_left (d^2) np
    have dp : 1 ≤ d^2 := Nat.pow_pos dn
    change templateTime d (labels N) (bits N) ≤ 1024*d^2 at cp
    change buildTime N ≤ 2^34*N^8*d^3 at cb
    change compiledTime N ≤ 2^21*N*d^2 at cl
    change framedTime N ≤ 2^35*N^8*d^3
    rw [Nat.mul_assoc (2^34)] at cb
    rw [Nat.mul_assoc (2^21)] at cl
    rw [framedTime,Nat.mul_assoc (2^35)]
    unfold d at *
    omega

#check framed_binary
#print axioms framed_binary
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
