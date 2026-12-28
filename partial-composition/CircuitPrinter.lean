module
public import CircuitOperands
public import UniformHeader

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.CircuitPrint
open BitTime
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (mulCost addrCost value)
variable {N t : ℕ} {l : List ℕ}

/- Bit accounting for the numerical loops. An action reserves a complete
   binary register operation, including operand transfers and scratch.
   Arithmetic uses full scans and schoolbook multiplication, not a unit
   cost product. A variable power-of-two shift or bit selection can count
   down the shift in binary with a full round trip per position, then
   copy the two fields. All such indices are < w by field_fit and row_index.
   Widening products use 2w temporary cells before copying the low word.
   No generic division or exponentiation is needed. -/
def bitPrice (w : ℕ) := 64*(w+1)^2

theorem price_covers (w : ℕ) :
    mulCost w w + addrCost w + (w+1)*(2*w+4) + 32*(w+1) ≤ bitPrice w := by
  unfold addrCost mulCost bitPrice
  nlinarith [Nat.zero_le (w^2)]

/-- Per-edge reserve: 96 for row/column splitting, comparison and
    Boolean combination. For a syndrome additionally charge k passes
    through up to k column records (including rewind). Each pass also
    pays for loop control, pattern selection and a full-width XOR.
    Charging this maximum even on padding and OR-of-halves rows avoids
    a random-access or a precomputed syndrome-table assumption. -/
def edgeOps (k : ℕ) := 96+k*(32+8*(k+1))

/-- 32 entry, header and exit actions; 24 per row including the unary
    width loop and counter resets; 8 per entry besides its predicate
    for decrement, test, transfers, push and branch. The products and
    sums in this and subsequent cost fields are observations only. -/
def blockOps (k m n : ℕ) := 32+m*(24+n*(8+edgeOps k))

private theorem row_length (f : ℕ → Bool) (n : ℕ) (o : List Bool) :
    (emitRow f n o).length = n+o.length := by
  induction n generalizing o with
  | zero => simp [emitRow]
  | succ n ih => rw [emitRow,ih,List.length_cons]; omega

private theorem block_length (n m : ℕ) (f : ℕ → ℕ → Bool) (o : List Bool) :
    (emitBlock n f m o).length = m*n+o.length := by
  induction m generalizing o with
  | zero => simp [emitBlock]
  | succ m ih => rw [emitBlock,ih,row_length,Nat.succ_mul]; omega

theorem layer_writes (tag : Bool) (m n : ℕ) (f : ℕ → ℕ → Bool) (o : List Bool) :
    (emitLayer tag m n f o).length = 3+m+m*n+o.length := by
  rw [emitLayer,List.length_cons,List.length_cons,row_length,List.length_cons,block_length]; omega

/-- In addition to the complete three rectangular loops, reserve 128
    register actions per stage for the dimension recurrence in `advance`:
    two sums for b, three shifts for q, slots and patterns, six products,
    four sums for the carried exponents, stack moves and loop control. -/
def stageOps (p : Data) (s : State) (t : ℕ) :=
  let slots := 2^s.slot
  let n := slots*(p.k*2^(2*(t+12)))
  let low := slots*(p.k*2)
  let mid := slots*2^p.k
  128+blockOps p.k s.arity mid+blockOps p.k mid low+blockOps p.k low n

def seed : State := ⟨2,0,0,[false,false,true,false]⟩

/-- Read the physical unary stage tape. The digit counter is reset on
    the separator. The work field is not read to make any decision. -/
def drive (p : Data) : List Bool → ℕ → State → State × ℕ
  | [], _, s => (s,8)
  | true::xs, t, s =>
    let z := drive p xs (t+1) s
    (z.1,z.2+8)
  | false::xs, t, s =>
    let z := drive p xs 0 (advance p s t)
    (z.1,z.2+stageOps p s t)

private theorem digit_run (p : Data) (n t : ℕ) (s : State) (xs : List Bool) :
    let z := drive p xs 0 (advance p s (t+n))
    drive p (List.replicate n true ++ false::xs) t s =
      (z.1,z.2+stageOps p s (t+n)+8*n) := by
  induction n generalizing t with
  | zero => simp [drive]
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,drive,ih,show t+(n+1) = t+1+n by omega]
    simp only [Nat.mul_succ,Nat.add_assoc]

def assemblyOps (p : Data) : List ℕ → ℕ
  | [] => 0
  | t::l => assemblyOps p l+stageOps p (assemble p l) t+8*t

theorem drive_eq (p : Data) (l : List ℕ) (xs : List Bool) :
    let z := drive p xs 0 (assemble p l)
    drive p (SequentialSweep.Routing.Uniform.pack l xs) 0 seed = (z.1,z.2+assemblyOps p l) := by
  induction l generalizing xs with
  | nil => rfl
  | cons t l ih =>
    rw [SequentialSweep.Routing.Uniform.pack,ih,digit_run,Nat.zero_add,assemble,assemblyOps]
    refine Prod.ext rfl ?_
    dsimp only; omega

/-- Terminal routine after the two scans of the size tape. Compute m
    by subtraction, parse the sign words using the separators actually
    returned by the sweep, then print the padding matrix and all layers.
    Include building the register-width template (4096 marks per bit),
    parsing N, restoring the size head, conversions of a,k,r and the
    column bank, and the seed, output headers and both port numbers. -/
def finish (src : List Bool) (a k r : ℕ) (hist : SequentialSweep.Track) (tape : List Bool) :
    List Bool × ℕ :=
  let N := value src
  let p := Data.mk a k (k-r) (collect (k-r) hist [])
  let z := drive p tape 0 seed
  let init := 128+8192*src.length+16*(a+k+r+hist.length)
  (output N z.1,bitPrice (4096*src.length)*(init+z.2+blockOps k z.1.arity N))

def postOps (N : ℕ) :=
  let k := groups N
  let l := plan N
  let init := 128+8192*(Nat.log 2 N+1)+16*(bits N+k+(k-labels N)+(history N).length)
  init+(8+assemblyOps (data N) l)+blockOps k (inputs N l) N

theorem finish_eq (large : 16 ≤ depth N) :
    let src := SequentialSweep.mask (Nat.log 2 N+1) N
    finish src (bits N) (groups N) (groups N-labels N) (history N)
      (SequentialSweep.Routing.Uniform.pack (plan N) []) =
      (payload (numericalCircuit N),bitPrice (width N)*postOps N) := by
  intro src
  have m : groups N-(groups N-labels N) = labels N := by have := (valid large).le; omega
  have size : value src = N := BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic.value_cell
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N)
  have len : src.length = Nat.log 2 N+1 := List.length_ofFn
  have run := drive_eq (data N) (plan N) []
  rw [drive] at run
  rw [finish,size,m,len]
  rw [← show data N = ⟨bits N,groups N,labels N,collect (labels N) (history N) []⟩ from rfl,
    run,output_eq,assemble_eq]
  rfl

end PartialComposition.Secret.Linear.Sweep.CircuitPrint
