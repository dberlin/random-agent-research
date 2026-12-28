module
public import SequentialChoiceReadOutput

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep
open BitTime LocalRead
open BitTime.Addresses.StageSynthesis.IndexConversion (flatBits read index read_eq)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ} {l : List ℕ}

private theorem width_cap (a : Addresses.Bank N l) (h : Addresses.Consumer.Widths (2*groups N+1) a) :
    stageWidth a ≤ 2*groups N+1 := by
  cases l with
  | nil => cases a; exact h
  | cons => cases a; exact h.2.2

private theorem parent_cap (large : 16 ≤ depth N) (v u w : ℕ) (hv : v ≤ 2*groups N+1)
    (h : u+1+bits N+w ≤ 2*groups N+1) :
    parentTime N v u w ≤ groups N * (2^18 * (Nat.log 2 N+1)^2) := by
  let d := Nat.log 2 N+1
  have gd := (bit_scale large).2.1
  have le := (valid large).le
  have pos : 1 ≤ d := Nat.succ_pos _
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) d
  have rd := read_budget large
  have child : childTime (bits N) u w ≤ 2^14*d^2 := by unfold childTime; omega
  have base : 1 ≤ groups N := Nat.two_pow_pos _
  have c := Nat.mul_le_mul_left (groups N) child
  have e := Nat.le_mul_of_pos_left (2^17*d^2) base
  have sum : groups N * (2^18*d^2) = groups N * (2^17*d^2) + groups N * (2^17*d^2) := by ring
  have scale : groups N * (2^14*d^2) ≤ groups N * (2^17*d^2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
  change parentTime N v u w ≤ groups N * (2^18*d^2)
  unfold parentTime resizeTime
  unfold d at *
  omega

private theorem stage_cap (large : 16 ≤ depth N) (a : Addresses.Bank N l)
    (h : Addresses.Consumer.Widths (2*groups N+1) a) :
    stageTime a ≤ 1+lookups N l*(2^19*(Nat.log 2 N+1)^2) := by
  let d := Nat.log 2 N+1
  induction l with
  | nil => cases a; simp [stageTime,lookups]
  | cons t l ih =>
    cases a with
    | layer u w rs prev =>
      rw [Addresses.Consumer.Widths] at h
      have old := ih prev h.1
      have n := Nat.pow_pos (show 0 < groups N from Nat.two_pow_pos _) (n:=l.length)
      have k : 0 < groups N := Nat.two_pow_pos _
      have pos := Nat.mul_pos n k
      have p := Nat.mul_le_mul_left (groups N ^ l.length) (parent_cap large _ u w (width_cap prev h.1) h.2.2)
      rw [← Nat.mul_assoc] at p
      have cost : u+1+bits N+w+1+4 ≤ 2^18*d^2 := by
        have := (bit_scale large).2.1
        have := Nat.le_self_pow (by decide : 2 ≠ 0) d
        omega
      have add := Nat.mul_le_mul_left (groups N^l.length*groups N) cost
      rw [Nat.mul_add _ _ 4] at add
      have sum : groups N^l.length*groups N*(2^19*d^2) =
          groups N^l.length*groups N*(2^18*d^2) + groups N^l.length*groups N*(2^18*d^2) := by ring
      rw [stageTime,layerTime,lookups,Nat.add_mul]
      rw [pow_succ (groups N) l.length]
      unfold d at *
      omega

def compiledTime (N : ℕ) := decodeTime (Nat.log 2 N+1) (Addresses.compile N (plan N)).bank

/-- This accounts for every physical transition after the three input
    field streams, the seed and the templates have been routed. -/
theorem compiled_budget (large : 16 ≤ depth N) :
    compiledTime N ≤ 2^21*N*(Nat.log 2 N+1)^2 := by
  let d := Nat.log 2 N+1
  let a := (Addresses.compile N (plan N)).bank
  let W := groups N^(plan N).length
  have wide := (Addresses.Consumer.compiled_safe large).2.1
  have bound := width_cap a wide
  have cap := stage_cap large a wide
  have count := (lookup_bound large (l:=plan N) (plan_spec large).2.2.2.2.2.1.le).1
  have width := (bit_scale large).2.2
  have dg := (bit_scale large).2.1
  have pos : 0 < W := Nat.pow_pos (Nat.two_pow_pos _)
  have dpos : 1 ≤ d := Nat.succ_pos _
  have sq := Nat.le_self_pow (by decide : 2 ≠ 0) d
  have wr : wordTime (stageWidth a) d + d + 7 ≤ 2^19*d^2 := by
    unfold wordTime resizeTime; omega
  have sum := Nat.mul_le_mul_left W wr
  rw [Nat.mul_add _ _ 7,Nat.mul_add _ _ d] at sum
  have w := Nat.mul_le_mul_right (2^19*d^2) width
  have k := Nat.mul_le_mul_right (2^19*d^2) count
  rw [Nat.mul_assoc] at k
  have eq : 2^21*N*d^2 = 4*(N*(2^19*d^2)) := by ring
  change stageTime a+1+1+writerTime W (stageWidth a) d ≤ 2^21*N*d^2
  unfold writerTime
  unfold d W at *
  omega

/-- The mathematical result is exactly the color and ordered low-first
    literals. Only the already framed field streams are machine inputs,
    not the abstract evaluator or the ordered vector. -/
theorem compiled_run (large : 16 ≤ depth N) (xs : List Bool) (h : xs.length = indexBits N (plan N)) :
    let d := Nat.log 2 N+1
    let a := (Addresses.compile N (plan N)).bank
    let z := emitTerm N large (index N xs h)
    Path decodeStep DecodePC.live (decodeStart d (read xs.reverse.toArray) a) (compiledTime N)
      (decoded N d (z.1 :: flatBits d z.2.1.toList)) ∧ compiledTime N ≤ 2^21*N*d^2 := by
  refine ⟨?_,compiled_budget large⟩
  have eq := Addresses.generate_spec large (index N xs h)
  rw [Addresses.generate,build_spec] at eq
  have p := decode_run large (Nat.log 2 N+1) (read xs.reverse.toArray) (Addresses.compile N (plan N)).bank
  dsimp only at p eq ⊢
  rw [read_eq xs h,eq] at p
  rw [read_eq xs h]
  exact p

#check compiled_budget
#print axioms compiled_budget
#check compiled_run
#print axioms compiled_run
end PartialComposition.Secret.Linear.Sweep.SequentialSweep
