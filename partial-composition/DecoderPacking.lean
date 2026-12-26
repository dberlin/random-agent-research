module
public import DecoderLayout

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

/- A sequential fixed-width output port for the entire workspace. The input
   cursor only advances at `next`; a load sees exactly the low w bits. The
   bit list is an output trace, not a register reversed at unit cost. -/
namespace Packing

inductive PC where
  | read (cells : List ℕ)
  | load (cells : List ℕ)
  | reset (x : ℕ) (cells : List ℕ)
  | bits (r x : ℕ) (cells : List ℕ)
  | low (r x : ℕ) (cells : List ℕ)
  | emit (r x : ℕ) (b : Bool) (cells : List ℕ)
  | shift (r x : ℕ) (cells : List ℕ)
  | dec (r x : ℕ) (cells : List ℕ)
  | next (cells : List ℕ)

inductive Action where
  | more (s : PC)
  | write (b : Bool) (s : PC)
  | halt

def step (w : ℕ) : PC → Action
  | .read [] => .halt
  | .read (x :: xs) => .more (.load (x :: xs))
  | .load xs => .more (.reset (xs.headD 0 % 2^w) xs)
  | .reset x xs => .more (.bits w x xs)
  | .bits 0 _ xs => .more (.next xs)
  | .bits (r+1) x xs => .more (.low (r+1) x xs)
  | .low r x xs => .more (.emit r x (x.testBit 0) xs)
  | .emit r x b xs => .write b (.shift r x xs)
  | .shift r x xs => .more (.dec r (x/2) xs)
  | .dec r x xs => .more (.bits (r-1) x xs)
  | .next xs => .more (.read xs.tail)

inductive Trace (w : ℕ) : PC → ℕ → List Bool → Prop where
  | halt {s} (h : step w s = .halt) : Trace w s 1 []
  | more {s s' t o} (h : step w s = .more s') (next : Trace w s' t o) : Trace w s (t+1) o
  | write {s s' t b o} (h : step w s = .write b s') (next : Trace w s' t o) :
      Trace w s (t+1) (b :: o)

theorem Trace.unique {w s t u a b} (h : Trace w s t a) (g : Trace w s u b) :
    t = u ∧ a = b := by
  induction h generalizing u b with
  | halt he => cases g with
    | halt _ => exact ⟨rfl,rfl⟩
    | more he' _ | write he' _ => rw [he] at he'; contradiction
  | more he _ ih => cases g with
    | more he' next => rw [he] at he'; cases he'; obtain ⟨rfl,rfl⟩ := ih next; exact ⟨rfl,rfl⟩
    | halt he' | write he' _ => rw [he] at he'; contradiction
  | write he _ ih => cases g with
    | write he' next => rw [he] at he'; cases he'; obtain ⟨rfl,rfl⟩ := ih next; exact ⟨rfl,rfl⟩
    | halt he' | more he' _ => rw [he] at he'; contradiction

private theorem stream {w y xs t o} (h : Trace w (.read xs) t o) (r x : ℕ) :
    Trace w (.bits r x (y :: xs)) (t+2+5*r) (cellBits r x ++ o) := by
  induction r generalizing x with
  | zero =>
    simp only [cellBits, List.ofFn_zero, List.nil_append, Nat.mul_zero, Nat.add_zero]
    exact .more rfl (.more rfl h)
  | succ r ih =>
    have e : cellBits (r+1) x = x.testBit 0 :: cellBits r (x/2) := by
      simp [cellBits, List.ofFn_succ, Nat.testBit_succ]
    rw [e,List.cons_append,Nat.mul_succ,← Nat.add_assoc]
    exact .more rfl (.more rfl (.write rfl (.more rfl (.more rfl (ih (x/2))))))

def cost (w n : ℕ) := n*(5*w+5)+1

/-- Exact output and clock, also for an empty workspace, zero width,
    and arbitrary high bits outside the compiled region. -/
theorem pack (w : ℕ) (xs : List ℕ) : Trace w (.read xs) (cost w xs.length) (flatBits w xs) := by
  induction xs with
  | nil =>
    simp only [cost,List.length_nil,Nat.zero_mul,Nat.zero_add,flatBits,List.flatMap_nil]
    exact .halt rfl
  | cons x xs ih =>
    have eq : cellBits w (x % 2^w) = cellBits w x := by
      unfold cellBits
      congr 1
      funext j
      simp [Nat.testBit_mod_two_pow,j.isLt]
    rw [show cost w (x :: xs).length = cost w xs.length+2+5*w+3 by
      simp only [cost, List.length_cons, Nat.succ_mul]; omega]
    change Trace _ _ _ (cellBits w x ++ flatBits w xs)
    rw [← eq]
    exact .more rfl (.more rfl (.more rfl (stream (y := x) ih w (x % 2^w))))

variable {N : ℕ}

theorem bit_bound (large : 16 ≤ depth N) :
    let w := (synthesize N).value.header.wordBits
    w * (cost w (wordSlots N) + Layout.budgetSteps N) ≤ 2^41*N^8*(Nat.log 2 N+1)^2 := by
  intro w
  let d := Nat.log 2 N+1
  have width : w ≤ 4097*d := by
    have h := (widths large).2.2.2.2.2
    have e : (synthesize N).value.header.outBits = d := by rw [synthesize_eq large]
    rw [e] at h; exact h
  have size := (storage_spec large).1
  have bits : wordSlots N * w ≤ 2^23*N^8*d := (Nat.le_add_right _ _).trans (storage_spec large).2.2
  have pos : 0 < N := by have := base_size large; omega
  have np : 0 < N^8 := Nat.pow_pos pos
  have nd : N^8 ≤ N^8*d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have fee : cost w (wordSlots N) ≤ 2^27*N^8*d := by
    rw [cost, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (wordSlots N) 5,
      Nat.mul_assoc 5, Nat.mul_assoc (2^27)]
    rw [Nat.mul_assoc (2^23)] at bits
    omega
  have enc : w*cost w (wordSlots N) ≤ 2^40*N^8*d^2 := by
    refine (Nat.mul_le_mul width fee).trans ?_
    calc
      _ = (4097*2^27)*N^8*d^2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have dec : w * Layout.budgetSteps N ≤ 2^40*N^8*d^2 := Layout.bit_bound large
  rw [Nat.mul_add]
  exact (Nat.add_le_add enc dec).trans_eq (by unfold d; ring)

/-- Compose the writer's physical cells, the bit emitter and the decoder
    starting at bit zero. No caller-supplied offset, length or width. -/
theorem written (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) (tail : List Bool) :
    let w := (synthesize N).value.header.wordBits
    let bank := (compile N (plan N)).bank
    let r := writeBank bank a (bankBase N)
    ∃ bits, Trace w (.read r.data.toList) (cost w (wordSlots N)) bits ∧
      Layout.Run N (bits ++ tail) (Layout.budgetSteps N)
        (some (flatWords bank,flatBits w (a.toList.drop r.next) ++ tail)) ∧
      w * (cost w (wordSlots N) + Layout.budgetSteps N) ≤ 2^41*N^8*(Nat.log 2 N+1)^2 := by
  intro w bank r
  have size : r.data.size = wordSlots N := by
    have h := (compiled_writeBank large T b a allocated).1
    rw [show wordSlots N - bankWords bank = bankBase N by
      rw [← bankBase_eq large]; exact Nat.add_sub_cancel _ _] at h
    exact h
  refine ⟨flatBits w r.data.toList,?_,(Layout.written large T b a allocated tail).1,bit_bound large⟩
  simpa only [Array.length_toList,size] using pack w r.data.toList

end Packing
end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
