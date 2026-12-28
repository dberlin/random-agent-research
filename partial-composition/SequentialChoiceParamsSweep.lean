module
public import SequentialChoiceParams

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

inductive BinarySweep where
  | setup (pc : Params)
  | run (src width : List Bool) (pc : SweepPC)

def BinarySweep.live : BinarySweep → Prop
  | .setup _ => True
  | .run _ _ pc => pc.live

def binaryStep : BinarySweep → BinarySweep
  | .setup (.halt src d m k) => .run src d (.start (initStart m k))
  | .setup pc => .setup (paramStep pc)
  | .run src d pc => .run src d (sweepStep pc)

def binaryTime (N : ℕ) :=
  let d := Nat.log 2 N+1
  paramTime d (labels N) (bits N) + 1 + sweepTime d d (labels N) (groups N)

/-- The sole input is the ordinary unpadded low-first expansion of N.
    At termination N and its binary width are available at home, beside
    the final row and the chronological, separator-delimited history. -/
theorem binary_sweep (large : 16 ≤ depth N) :
    let d := Nat.log 2 N+1
    let src := mask d N
    let m := labels N
    let k := groups N
    Path binaryStep BinarySweep.live (.setup (paramStart src)) (binaryTime N)
      (.run src (mask d d) (.iterate (.halt (loopRow (2*k+1) (run m k).1)
        (loopHistory (run m k).2)))) ∧
      binaryTime N ≤ 2^33 * N^8 * d^3 := by
  let d := Nat.log 2 N+1
  let src := mask d N
  have pre : Path binaryStep BinarySweep.live _ _ _ := (params_run large).lift .setup (by
    intro pc live; cases pc <;> first | exact ⟨trivial,rfl⟩ | exact live.elim)
  obtain ⟨body,cost⟩ := sweep_parameters large
  have exec : Path binaryStep BinarySweep.live _ _ _ := body.lift (BinarySweep.run src (mask d d))
    (by intro pc live; exact ⟨live,rfl⟩)
  refine ⟨(pre.last trivial).trans exec,?_⟩
  have pos : 1 ≤ N^8 := (by decide : 1 ≤ (2^51)^8).trans (Nat.pow_le_pow_left (base_size large) _)
  have sq : d^2 ≤ d^3 := Nat.pow_le_pow_right (by unfold d; omega) (by decide)
  have extra : 512*d^2 ≤ 512 * (N^8*d^3) :=
    Nat.mul_le_mul_left _ (sq.trans (Nat.le_mul_of_pos_left _ pos))
  have paid : paramTime d (labels N) (bits N) + 1 ≤ 512 * (N^8*d^3) :=
    (params_budget large).trans extra
  change paramTime d (labels N) (bits N) + 1 + sweepTime d d (labels N) (groups N) ≤
    2^33 * N^8 * d^3
  change sweepTime d d (labels N) (groups N) ≤ 2^32 * N^8 * d^3 at cost
  rw [Nat.mul_assoc (2^32)] at cost
  rw [Nat.mul_assoc (2^33)]
  omega

#check binary_sweep
#print axioms binary_sweep
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
