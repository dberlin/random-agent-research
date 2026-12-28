module
public import UniformPad
public import UniformPrinted

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
open BitTime.Addresses.StageSynthesis.IndexConversion (index flatBits value)
open BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic (Path)
variable {N : ℕ}

private theorem zero_extend (n : ℕ) (xs : List Bool) :
    value (List.replicate n false ++ xs) = value xs := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.cons_append]; exact ih

private theorem reverse_value (xs : List Bool) :
    value xs.reverse = BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic.value xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic.value,
      ← ih,Nat.add_comm]
    simp [value,List.foldl_append]

private theorem canonical (i : Fin (termCount N (plan N))) :
    let L := indexBits N (plan N)
    let ys := paddedIndex L (binary i.val)
    (binary i.val).length ≤ L ∧ ∃ h : ys.length = L, index N ys h = i := by
  intro L ys
  have hi : i.val < 2^L := i.isLt.trans_eq (termCount_dyadic _ _)
  have len : (binary i.val).length ≤ L := by
    rw [show (binary i.val).length = Nat.log 2 i.val+1 from List.length_ofFn]
    exact Nat.log_lt_of_lt_pow' (indexBits_pos N (plan N)).ne' hi
  have size : ys.length = L := by
    rw [show ys = List.replicate (L-(binary i.val).length) false ++ (binary i.val).reverse from rfl,
      List.length_append,List.length_replicate,List.length_reverse]; omega
  refine ⟨len,size,Fin.ext ?_⟩
  change value (paddedIndex L (binary i.val)) = i.val
  rw [paddedIndex,zero_extend,reverse_value]
  exact BitTime.Addresses.StageSynthesis.IndexConversion.SequentialArithmetic.value_cell
    (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i.val)

/-- Both inputs are ordinary, unpadded binary integers with low bits
    first (zero is represented by a single zero). In particular, the
    caller need not compute L, h, k or any of the stage widths. -/
theorem integer_run (large : 16 ≤ depth N) (i : Fin (termCount N (plan N))) :
    let d := Nat.log 2 N+1
    let z := emitTerm N large i
    let out := z.1 :: flatBits d z.2.1.toList
    ∃ n ≤ 2^37*N^8*d^3, n ≤ N^12 ∧
      Path integerStep IntegerPC.live (integerBoot (binary N) (binary i.val)) n (.run (Routing.stop N out)) ∧
      ¬ IntegerPC.live (.run (Routing.stop N out)) := by
  obtain ⟨len,h,eq⟩ := canonical i
  have start := pad_start large _ len
  obtain ⟨p,done,cost⟩ := Routing.binary_run large _ h
  rw [eq] at p done
  have q : Path integerStep IntegerPC.live _ _ _ := p.lift .run (by intro pc live; exact ⟨live,rfl⟩)
  obtain ⟨n,time,run⟩ := start.trans ⟨_,le_rfl,q⟩
  have bound : n ≤ 2^37*N^8*(Nat.log 2 N+1)^3 := by
    have sz := base_size large
    have ord : N^2 ≤ N^8*(Nat.log 2 N+1)^3 := (Nat.pow_le_pow_right (by omega : 0 < N)
      (by decide : 2 ≤ 8)).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _)))
    rw [Nat.mul_assoc (2^36)] at cost
    rw [Nat.mul_assoc (2^37)]
    omega
  exact ⟨n,bound,bound.trans (polynomial_bound large),run,done⟩

end PartialComposition.Secret.Linear.Sweep.SequentialSweep.Routing.Uniform
