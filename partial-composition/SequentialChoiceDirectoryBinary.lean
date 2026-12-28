module
public import SequentialChoiceDirectory

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

/-- Consume the spent row entirely before turning the history into the
    directory. N and the binary length d remain available to the decoder. -/
inductive DirectoryBuild where
  | sweep (pc : BinarySweep)
  | discard (src width : List Bool) (row history : Track)
  | build (src width : List Bool) (pc : DirectoryPC)

def DirectoryBuild.live : DirectoryBuild → Prop
  | .build _ _ pc => pc.live
  | _ => True

def buildStep : DirectoryBuild → DirectoryBuild
  | .sweep (.run src d (.iterate (.halt s h))) => .discard src d s h
  | .sweep pc => .sweep (binaryStep pc)
  | .discard src d (_::s) h => .discard src d s h
  | .discard src d [] h => .build src d (directoryStart h)
  | .build src d pc => .build src d (directoryStep pc)

private theorem lift_sweep (pc : BinarySweep) (live : pc.live) :
    DirectoryBuild.live (.sweep pc) ∧ buildStep (.sweep pc) = .sweep (binaryStep pc) := by
  cases pc with
  | setup => exact ⟨trivial,rfl⟩
  | run src d pc =>
    cases pc with
    | start => exact ⟨trivial,rfl⟩
    | iterate pc => cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim

private theorem discard_run (src d : List Bool) (s h : Track) :
    Path buildStep DirectoryBuild.live (.discard src d s h) (s.length+1)
      (.build src d (directoryStart h)) := by
  induction s with
  | nil => exact .more trivial (.nil _)
  | cons x s ih => exact .more trivial ih

def buildTime (N : ℕ) := binaryTime N + 1 + (2^labels N * (2*groups N+2)+1) +
  directoryTime (labels N) (groups N)

theorem directory_budget (large : 16 ≤ depth N) :
    directoryTime (labels N) (groups N) ≤ 2^17 * (Nat.log 2 N+1)^2 := by
  let d := Nat.log 2 N+1
  have pd : 1 ≤ d := Nat.succ_pos _
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) d
  have width := (bit_scale large).2.1
  have bound : labels N ≤ 8*d := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.mul_comm 8,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le _
  have calls : groups N * (4*labels N+2) ≤ 69632*d^2 := by
    refine (Nat.mul_le_mul width (show 4*labels N+2 ≤ 34*d by omega)).trans ?_
    exact le_of_eq (by unfold d; ring)
  have eq : directoryTime (labels N) (groups N) =
      3*labels N+5+groups N*(4*labels N+2) := by unfold directoryTime; ring
  change directoryTime (labels N) (groups N) ≤ 2^17*d^2
  omega

/-- From the binary size alone to the exact compact systematic directory.
    The ending tapes are the original N, its width in binary, and k*m bits
    in column-major order, low bit first within each column. -/
theorem binary_directory (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    let src := mask d N
    Path buildStep DirectoryBuild.live (.sweep (.setup (paramStart src))) (buildTime N)
      (.build src (mask d d) (.halt (directoryBits N))) ∧
    buildTime N ≤ 2^34 * N^8 * d^3 := by
  let d := Nat.log 2 N+1
  let src := mask d N
  let s := loopRow (2*groups N+1) (run (labels N) (groups N)).1
  let h := loopHistory (run (labels N) (groups N)).2
  obtain ⟨p,cost⟩ := binary_sweep large
  constructor
  · have pre := p.lift DirectoryBuild.sweep lift_sweep
    have clean := discard_run src (mask d d) s h
    rw [show s.length = 2^labels N * (2*groups N+2) by simp [s,loopRow,row_size]] at clean
    have post : Path buildStep DirectoryBuild.live _ _ _ := (directory_run large).lift
      (DirectoryBuild.build src (mask d d)) (by intro pc live; exact ⟨live,rfl⟩)
    exact ((pre.last trivial).trans clean).trans post
  · have pd : 1 ≤ d := Nat.succ_pos _
    have pos : 1 ≤ N^8 := (by decide : 1 ≤ (2^51)^8).trans (Nat.pow_le_pow_left (base_size large) _)
    have power : d^2 ≤ d^3 := Nat.pow_le_pow_right pd (by decide)
    have cover : d^2 ≤ N^8*d^3 := power.trans (Nat.le_mul_of_pos_left _ pos)
    have high := Nat.le_self_pow (by decide : 2 ≠ 0) d
    have post := (directory_budget large).trans (Nat.mul_le_mul_left _ cover)
    obtain ⟨size,width,_⟩ := bit_scale large
    have cells : 2^labels N*(2*groups N+2) ≤ 8196*(N^8*d^3) := by
      refine (Nat.mul_le_mul size (show 2*groups N+2 ≤ 4098*d^3 by omega)).trans ?_
      exact le_of_eq (by ring)
    change binaryTime N ≤ 2^33 * N^8 * d^3 at cost
    rw [Nat.mul_assoc (2^33)] at cost
    change buildTime N ≤ 2^34 * N^8 * d^3
    rw [buildTime,Nat.mul_assoc (2^34)]
    omega

#check directory_budget
#print axioms directory_budget
#check binary_directory
#print axioms binary_directory
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
