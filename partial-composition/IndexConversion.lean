module
public import StageSynthesis

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

variable {N : ℕ}

/- Input is a sequential stream, most significant bit first, terminated by
   EOF. The paper uses exactly L bits, including leading zeroes. There is
   no numerical range test: the list has exactly 2^L entries. `value` and
   `index` specify the answer; the machine never forms this large integer. -/
def value (xs : List Bool) := xs.foldl (fun x b => 2*x + b.toNat) 0

theorem value_spec (xs : List Bool) : value xs < 2^xs.length ∧
    ∀ j, (value xs).testBit j = xs.reverse[j]?.getD false := by
  induction xs using List.reverseRecOn with
  | nil => simp [value]
  | append_singleton xs b ih =>
    have h : b.toNat < 2^1 := by cases b <;> decide
    have eq : value (xs ++ [b]) = 2^1 * value xs + b.toNat := by
      simp [value, List.foldl_append]
    rw [eq, List.length_append, List.length_singleton, pow_succ _ xs.length]
    refine ⟨by have := ih.1; omega, fun j => ?_⟩
    rw [Nat.testBit_two_pow_mul_add _ h, List.reverse_append]
    cases j with
    | zero => cases b <;> rfl
    | succ j => simpa using ih.2 j

def index (N : ℕ) (xs : List Bool) (h : xs.length = indexBits N (plan N)) :
    Fin (termCount N (plan N)) :=
  ⟨value xs, by rw [termCount_dyadic, ← h]; exact (value_spec xs).1⟩

/-- Tail loop into one preallocated bit bank. Test EOF at the boundary,
    without scanning the tail of a malformed stream. The second projection
    observes the number of bit transfers from the stream (not EOF tests). -/
def scan : ℕ → List Bool → Array Bool → Option (Array Bool) × ℕ
  | 0, [], a => (some a, a.size)
  | 0, _ :: _, a => (none, a.size)
  | n+1, [], a => (none, a.size-(n+1))
  | n+1, b :: bs, a => scan n bs (a.setIfInBounds n b)

private theorem scan_spec (n : ℕ) (xs : List Bool) (a : Array Bool) (cap : n ≤ a.size) :
    scan n xs a = (if xs.length = n then some (xs.reverse ++ a.toList.drop n).toArray
      else none, a.size-n + min n xs.length) := by
  induction n generalizing xs a with
  | zero => cases xs <;> simp [scan]
  | succ n ih =>
    cases xs with
    | nil => simp [scan]
    | cons b bs =>
      have fit : n < a.toList.length := by simpa using cap
      have write : (a.setIfInBounds n b).toList.drop n = b :: a.toList.drop (n+1) := by
        rw [Array.toList_setIfInBounds, List.drop_eq_getElem_cons (by simpa using fit),
          List.drop_set_of_lt (Nat.lt_succ_self n), List.getElem_set_self]
      rw [scan, ih _ _ (by rw [Array.size_setIfInBounds]; omega), write,
        Array.size_setIfInBounds, List.length_cons, List.reverse_cons, List.append_assoc]
      exact Prod.ext (by simp) (by omega)

/-- Four word steps per initialized bit, eight per copied bit (including
    input advance, EOF/bounds tests, decrement, write and loop control),
    eight for setup and exit. Eight scalar slots plus L separate bit cells.
    As for `synthesize`, the counter is an observation, not a register. -/
def convert (L : ℕ) (xs : List Bool) : Paid (Option (Array Bool)) :=
  let r := scan L xs (Array.replicate L false)
  ⟨r.1, 8 + 4*L + 8*r.2, max 1 L, 8⟩

theorem convert_spec (L : ℕ) (xs : List Bool) : convert L xs =
    ⟨if xs.length = L then some xs.reverse.toArray else none,
      8 + 4*L + 8*min L xs.length, max 1 L, 8⟩ := by
  simp [convert, scan_spec L xs _ (by simp : L ≤ (Array.replicate L false).size)]

def read (a : Array Bool) (j : ℕ) := a[j]?.getD false

/-- The read adapter is only a single indexed access. The consumer's
    `InTape` proof ensures it never needs the default branch. -/
theorem read_eq (xs : List Bool) (h : xs.length = indexBits N (plan N)) :
    read xs.reverse.toArray = LocalRead.extend (tape N (index N xs h)) := by
  funext j
  rw [read, List.getElem?_toArray, LocalRead.extend]
  split
  · exact ((value_spec xs).2 j).symm
  · rw [List.getElem?_eq_none (by rw [List.length_reverse]; omega)]; rfl

/-- Every numerical entry has a valid encoding, including entry zero.
    The encoding is used only as a witness, not as a machine input oracle. -/
theorem covers (i : Fin (termCount N (plan N))) :
    ∃ (xs : List Bool) (h : xs.length = indexBits N (plan N)), index N xs h = i := by
  let xs := (List.ofFn (tape N i)).reverse
  have h : xs.length = indexBits N (plan N) := by simp [xs]
  refine ⟨xs,h,?_⟩
  have e : tape N (index N xs h) = tape N i := by
    funext j
    change (value xs).testBit j.val = _
    rw [(value_spec xs).2]
    simp [xs, j.isLt]
  exact (tape_spec N _).symm.trans ((congrArg (bitIndex N (plan N)) e).trans (tape_spec N i))

/-- Price the first sizing pass and conversion even on rejection. On
    success `fromSize` pays again for synthesis; no sharing is assumed. -/
def inputCharge (N : ℕ) (xs : List Bool) :=
  let r := synthesize N
  r.value.header.wordBits * (r.steps + (convert r.value.tapeBits xs).steps)

def fromBinary (large : 16 ≤ depth N) (xs : List Bool) :=
  let r := synthesize N
  let c := convert r.value.tapeBits xs
  let start := r.value.header.wordBits * (r.steps + c.steps)
  match c.value with
  | none => (none, start)
  | some a =>
    let o := fromSize large (read a)
    (some (o.1, o.2.1), start + o.2.2)

private theorem tapeWidth (large : 16 ≤ depth N) :
    (synthesize N).value.tapeBits = indexBits N (plan N) := by rw [synthesize_eq large]

private theorem wordWidth (large : 16 ≤ depth N) :
    (synthesize N).value.header.wordBits = 2*groups N+1 := by rw [synthesize_eq large]

private theorem input_bound (large : 16 ≤ depth N) (xs : List Bool) :
    inputCharge N xs ≤ 2^32*N^8*(Nat.log 2 N+1)^2 := by
  obtain ⟨_,k,_⟩ := bit_scale large
  have limit := (widths large).2.2.2.2.1
  have time := (synthesize_spec large).2.1
  have nz : N ≠ 0 := by have := base_size large; omega
  have d := Nat.log_lt_self 2 nz
  have n := Nat.le_self_pow (by decide : 8 ≠ 0) N
  have hd : N^8 ≤ N^8*(Nat.log 2 N+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  simp only [inputCharge, wordWidth large, convert_spec]
  refine (Nat.mul_le_mul (show 2*groups N+1 ≤ 4097*(Nat.log 2 N+1) by omega)
    (show _ ≤ 1500*(N^8*(Nat.log 2 N+1)) by omega)).trans ?_
  calc
    _ = (4097*1500)*N^8*(Nat.log 2 N+1)^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Storage schedule in words, keeping even superseded layers. Count the
    seed plus scratch; for each layer reserve 32 control/stack slots,
    eight per parent (rank/slot pointers, row descriptor, shared slot and
    pattern, temporaries), and two per child (low pointer and literal).
    `reads`, `columns`, etc. are observations, not stored data. -/
def bankWords : {l : List ℕ} → Bank N l → ℕ
  | [], .seed _ => 32
  | _ :: _, .layer _ _ rows old =>
    bankWords old + 32 + 8*rows.size + 2*(rows.size*groups N)

private theorem bank_bound {l : List ℕ} (bank : Bank N l) :
    bankWords bank ≤ 32 + 42*lookups N l := by
  induction bank with
  | seed => simp [bankWords, lookups]
  | @layer t l u w rows old ih =>
    have k : 0 < groups N := Nat.two_pow_pos _
    have p : 0 < groups N ^ l.length := Nat.pow_pos k
    have := Nat.le_mul_of_pos_right (groups N ^ l.length) k
    simp only [bankWords, Vector.size, lookups, pow_succ]
    omega

/-- Padded storage reservation, also valid on early exit. The sweep uses
    two alternating rows; 128(k+1) covers history and compact columns,
    bit-adder stack and sweep scratch. Reserve both synthesis workspaces,
    the conversion scalars, one word per input bit (conservative) and the
    full bank above. The serialized color and literal bits are separate.
    This is a data-bank charge, not the heap size of evaluating Lean. -/
def wordSlots (N : ℕ) :=
  let r := synthesize N
  let p := r.value
  let s := run N p.size.seed p.stages
  2*2^p.header.m + 128*(p.header.k+1) + 2*r.cells + 8 + p.tapeBits + bankWords s.bank

def storageBits (N : ℕ) :=
  let p := (synthesize N).value
  wordSlots N * p.header.wordBits + (1 + p.size.p*p.header.outBits)

/-- Fit even the padded word bank in the address space. The bit count
    includes the output, but excludes the read-only input stream. -/
theorem storage_spec (large : 16 ≤ depth N) :
    wordSlots N ≤ 1024*N^8 ∧ wordSlots N < 2^(2*groups N+1) ∧
    storageBits N ≤ 2^23*N^8*(Nat.log 2 N+1) := by
  obtain ⟨s,k,w⟩ := bit_scale large
  have count := (lookup_bound large (l := plan N) (plan_spec large).2.2.2.2.2.1.le).1
  have space := (synthesize_spec large).2.2.1
  have tapeCap := (widths large).2.2.2.2.1
  rw [tapeWidth large] at tapeCap
  have nz : N ≠ 0 := by have := base_size large; omega
  have dn : depth N < N := (Nat.log_le_self _ _).trans_lt (Nat.log_lt_self 2 nz)
  have kn : groups N ≤ N := (Nat.le_mul_of_pos_left _ (by decide : 0 < 2^51)).trans
    (scale large).1
  have n := Nat.le_self_pow (by decide : 8 ≠ 0) N
  have cells : wordSlots N ≤ 1024*N^8 := by
    have h := bank_bound (run N (measure N (plan N)).seed (plan N)).bank
    dsimp only [wordSlots]
    rw [synthesize_eq large]
    dsimp only
    omega
  refine ⟨cells, ?_, ?_⟩
  · have a := label_bound N
    obtain ⟨m,pos,_⟩ := group_bound large
    have e := Nat.pow_lt_pow_right (by decide : 1 < 2) (show 10+labels N < 2*groups N+1 by omega)
    rw [pow_add] at e
    omega
  · have p := (widths large).1
    have out : (synthesize N).value.header.outBits = Nat.log 2 N+1 := by rw [synthesize_eq large]
    simp only [storageBits, wordWidth large, out, p]
    have words := Nat.mul_le_mul cells (show 2*groups N+1 ≤ 4097*(Nat.log 2 N+1) by omega)
    have io := Nat.mul_le_mul_right (Nat.log 2 N+1) (w.trans n)
    have pos : N^8 ≤ N^8*(Nat.log 2 N+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [show 1024*N^8*(4097*(Nat.log 2 N+1)) = (1024*4097)*(N^8*(Nat.log 2 N+1)) by ring] at words
    rw [Nat.mul_assoc (2^23)]
    omega

/-- The converted bank has the right physical length for every load in
    the *actual* run, and the conversion registers fit the common word.
    No stack proportional to the input length is needed for `scan`. -/
theorem convert_safe (large : 16 ≤ depth N) (xs : List Bool) :
    let p := (synthesize N).value
    let c := convert p.tapeBits xs
    let s := run N p.size.seed p.stages
    c.steps ≤ 8+12*p.tapeBits ∧ c.cells = 8 ∧ c.peak < 2^p.header.wordBits ∧
    ∀ a, c.value = some a → a.size = p.tapeBits ∧ InTape a.size s.bank ∧
      Consumer.Widths p.header.wordBits s.bank := by
  have cap := (widths large).2.2.2.2.1
  rw [tapeWidth large] at cap
  have pos := indexBits_pos N (plan N)
  obtain ⟨safe,wide,bound⟩ := Consumer.compiled_safe large
  rw [synthesize_eq large]
  dsimp only
  rw [convert_spec]
  refine ⟨by dsimp only; omega, rfl, by dsimp only; omega, ?_⟩
  intro a ha
  dsimp only at ha
  split at ha
  next h =>
    cases ha
    rw [List.size_toArray, List.length_reverse, h]
    exact ⟨rfl,safe,wide⟩
  next => contradiction

/-- All and only well-framed binary strings are accepted. `readBack` is
    an observer of the actual serialized bits, not an extra decoding pass.
    Only input conversion is a sequential traversal: the inherited sweep,
    directory, address and tape accesses are priced random-access steps. -/
theorem fromBinary_spec (large : 16 ≤ depth N) (xs : List Bool) :
    let o := fromBinary large xs
    let L := indexBits N (plan N)
    let W := groups N ^ (plan N).length
    let d := Nat.log 2 N+1
    (if h : xs.length = L then
      let t := emitTerm N large (index N xs h)
      ∃ y, o.1 = some y ∧ (y.1, (y.2.map readBack).toArray) = (t.1, t.2.1.toArray) ∧
        y.2.size = W ∧ (∀ j : Fin y.2.size, y.2[j.val].size = d)
     else o.1 = none ∧ o.2 = inputCharge N xs) ∧
    31*W ≤ L ∧ L ≤ 80*W ∧ (synthesize N).value.header.wordBits ≤ 4097*d ∧
    o.2 ≤ 2^33*N^8*d^2 ∧ storageBits N ≤ 2^23*N^8*d := by
  obtain ⟨_,_,size,_,_,_,_,_,⟨a⟩,_⟩ := linear_degree large
  obtain ⟨lo,hi⟩ := a.indexBits_bounds large size
  have wide := (bit_scale large).2.1
  have pre := input_bound large xs
  have space := (storage_spec large).2.2
  have len : (synthesize N).value.stages = plan N := by rw [synthesize_eq large]
  have out : (synthesize N).value.header.outBits = Nat.log 2 N+1 := by rw [synthesize_eq large]
  have width : (synthesize N).value.header.wordBits ≤ 4097*(Nat.log 2 N+1) := by
    rw [wordWidth large]; omega
  dsimp only
  simp only [fromBinary, tapeWidth large, convert_spec, inputCharge] at pre ⊢
  by_cases h : xs.length = indexBits N (plan N)
  · simp only [h, ↓reduceIte, read_eq xs h]
    obtain ⟨correct,time⟩ := fromSize_spec large (index N xs h)
    simp only [h] at pre
    refine ⟨⟨_,rfl,correct,?_,?_⟩,lo,hi,width,?_,space⟩
    · simp only [Vector.size, len]
    · intro j; exact out
    · rw [Nat.mul_assoc (2^33)]
      rw [Nat.mul_assoc (2^32)] at pre time
      omega
  · simp only [h, ↓reduceIte]
    refine ⟨⟨trivial,trivial⟩,lo,hi,width,pre.trans ?_,space⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
