module
public import FlatReads

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

variable {N : ℕ} {l : List ℕ}

/- The cursor starts at bit zero of the *whole* workspace. Its only data
   registers are the supplied width and two decreasing counts. The elapsed
   time below is an observation; neither the bit offset nor the price is
   formed in a register. There is no indexing, multiplication or `drop` in
   either loop. -/
namespace Position

inductive PC where
  | words (n : ℕ) (xs : List Bool)
  | decWord (n : ℕ) (xs : List Bool)
  | reset (n : ℕ) (xs : List Bool)
  | bits (n k : ℕ) (xs : List Bool)
  | eof (n k : ℕ) (xs : List Bool)
  | move (n k : ℕ) (xs : List Bool)
  | decBit (n k : ℕ) (xs : List Bool)

/-- One branch, register operation or head move per transition. The two
    terminal branches return the residual stream or signal truncation. -/
def step (w : ℕ) : PC → Sum PC (Option (List Bool))
  | .words 0 xs => .inr (some xs)
  | .words (n+1) xs => .inl (.decWord (n+1) xs)
  | .decWord n xs => .inl (.reset (n-1) xs)
  | .reset n xs => .inl (.bits n w xs)
  | .bits n 0 xs => .inl (.words n xs)
  | .bits n (k+1) xs => .inl (.eof n (k+1) xs)
  | .eof _ _ [] => .inr none
  | .eof n k (x :: xs) => .inl (.move n k (x :: xs))
  | .move n k xs => .inl (.decBit n k xs.tail)
  | .decBit n k xs => .inl (.bits n (k-1) xs)

abbrev Result := Option (List Bool) × ℕ

/-- Exact halting trace, including the last test. No stuttering at halt. -/
inductive Trace (w : ℕ) : PC → ℕ → Result → Prop where
  | halt {s t y} (h : step w s = .inr y) : Trace w s t (y,t+1)
  | more {s s' t r} (h : step w s = .inl s') (next : Trace w s' (t+1) r) : Trace w s t r

theorem Trace.unique {w s t r r'} (h : Trace w s t r) (h' : Trace w s t r') : r = r' := by
  induction h generalizing r' with
  | halt he => cases h' with
    | halt he' => rw [he] at he'; cases he'; rfl
    | more he' _ => rw [he] at he'; contradiction
  | more he _ ih => cases h' with
    | halt he' => rw [he] at he'; contradiction
    | more he' hnext => rw [he] at he'; cases he'; exact ih hnext

def cross : ℕ → List Bool → ℕ → Result
  | 0, xs, t => (some xs, t+1)
  | _+1, [], t => (none, t+2)
  | k+1, _ :: xs, t => cross k xs (t+4)

def walk (w : ℕ) : ℕ → List Bool → ℕ → Result
  | 0, xs, t => (some xs, t+1)
  | n+1, xs, t =>
    match cross w xs (t+3) with
    | (none,u) => (none,u)
    | (some ys,u) => walk w n ys u

private theorem cross_trace (w n k : ℕ) (xs : List Bool) (t : ℕ) (r : Result)
    (cont : match cross k xs t with
      | (none,u) => r = (none,u)
      | (some ys,u) => Trace w (.words n ys) u r) : Trace w (.bits n k xs) t r := by
  induction k generalizing t xs with
  | zero => exact .more rfl cont
  | succ k ih =>
    cases xs with
    | nil =>
      change r = (none,t+2) at cont
      subst r
      exact .more rfl (.halt rfl)
    | cons x xs => exact .more rfl (.more rfl (.more rfl (.more rfl (ih xs (t+4) cont))))

theorem walk_trace (w n : ℕ) (xs : List Bool) (t : ℕ) :
    Trace w (.words n xs) t (walk w n xs t) := by
  induction n generalizing xs t with
  | zero => exact .halt rfl
  | succ n ih =>
    refine .more rfl (.more rfl (.more rfl (cross_trace w n w xs (t+3) _ ?_)))
    rw [walk]
    cases cross w xs (t+3) with
    | mk o u => cases o with
      | none => rfl
      | some ys => exact ih ys u

private theorem cross_spec (k : ℕ) (xs : List Bool) (t : ℕ) :
    cross k xs t = if k ≤ xs.length then (some (xs.drop k),t+4*k+1)
      else (none,t+4*xs.length+2) := by
  induction k generalizing xs t with
  | zero => simp [cross]
  | succ k ih =>
    cases xs with
    | nil => simp [cross]
    | cons b xs =>
      simp only [cross, ih, List.length_cons, Nat.succ_le_succ_iff, List.drop_succ_cons]
      split <;> congr 1 <;> omega

def cost (w n : ℕ) := n*(4*w+4)+1

private theorem walk_spec (w n : ℕ) (xs : List Bool) (t : ℕ) :
    if n*w ≤ xs.length then walk w n xs t = (some (xs.drop (n*w)),t+cost w n)
    else (walk w n xs t).1 = none ∧ (walk w n xs t).2 ≤ t+cost w n := by
  induction n generalizing xs t with
  | zero => simp [walk, cost]
  | succ n ih =>
    rw [walk, cross_spec, Nat.succ_mul]
    by_cases h : w ≤ xs.length
    · rw [ite_eq_left h]
      have e := ih (xs.drop w) (t+3+4*w+1)
      rw [List.length_drop, List.drop_drop, Nat.add_comm w (n*w)] at e
      simp only [cost, Nat.succ_mul] at e ⊢
      split at e <;> split
      · rw [e]; congr 1; omega
      · omega
      · omega
      · exact ⟨e.1, by have := e.2; omega⟩
    · rw [ite_eq_right h, ite_eq_right (by omega : ¬ n*w+w ≤ xs.length)]
      simp only [cost, Nat.succ_mul]
      exact ⟨trivial,by omega⟩

end Position

open Position in
def position (w n : ℕ) (xs : List Bool) := walk w n xs 0

/-- Arbitrary bit input, including an incomplete final word. On success
    exactly `n*w` moves and `n*(4*w+4)+1` transitions; even failure stays
    inside that transition budget. `drop` specifies, never implements. -/
theorem position_spec (w n : ℕ) (xs : List Bool) :
    Position.Trace w (.words n xs) 0 (position w n xs) ∧
    (position w n xs).2 ≤ Position.cost w n ∧
    (if n*w ≤ xs.length then position w n xs = (some (xs.drop (n*w)), Position.cost w n)
      else (position w n xs).1 = none) := by
  have e := Position.walk_spec w n xs 0
  simp only [Nat.zero_add] at e
  refine ⟨Position.walk_trace _ _ _ _, ?_⟩
  unfold position
  split at e <;> rename_i h
  · rw [ite_eq_left h, e]; exact ⟨le_rfl,rfl⟩
  · rw [ite_eq_right h]; exact ⟨e.2,e.1⟩

/-- Characterize *all* successful halts of the transition system. In
    particular, there is no earlier successful run with the same output. -/
theorem position_trace_iff (w n : ℕ) (xs ys : List Bool) (t : ℕ) :
    Position.Trace w (.words n xs) 0 (some ys,t) ↔
      n*w ≤ xs.length ∧ ys = xs.drop (n*w) ∧ t = n*(4*w+4)+1 := by
  obtain ⟨trace,_,spec⟩ := position_spec w n xs
  split at spec
  next h =>
    rw [spec] at trace
    constructor
    · intro run
      have eq := run.unique trace
      exact ⟨h,Option.some.inj (congrArg Prod.fst eq),congrArg Prod.snd eq⟩
    · rintro ⟨_,rfl,rfl⟩; exact trace
  next h =>
    constructor
    · intro run
      rw [trace.unique run] at spec
      contradiction
    · exact fun e => (h e.1).elim

/-- Fixed-width cells, low bit first as in `Consumer.serialize`. Cells
    outside the written region may contain arbitrary naturals: only their
    low `w` bits are present, and we never have to recover those naturals. -/
def cellBits (w x : ℕ) := List.ofFn fun j : Fin w => x.testBit j.val

def flatBits (w : ℕ) (xs : List ℕ) := xs.flatMap (cellBits w)

theorem flatBits_length (w : ℕ) (xs : List ℕ) : (flatBits w xs).length = xs.length*w := by
  simp [flatBits, List.length_flatMap, cellBits, List.map_const']

theorem position_prefix (w : ℕ) (pre : List ℕ) (tail : List Bool) :
    position w pre.length (flatBits w pre ++ tail) = (some tail, Position.cost w pre.length) := by
  have h := (position_spec w pre.length (flatBits w pre ++ tail)).2.2
  rw [ite_eq_left (by rw [List.length_append, flatBits_length]; omega),
    ← flatBits_length w pre, List.drop_left] at h
  exact h

/-- Decode only the prescribed number of whole cells, never predecode
    the skipped words or the unused suffix. The payload is staged for the
    existing word parser; staging and parsing are not positioning costs. -/
def pullCell : ℕ → List Bool → Option (ℕ × List Bool)
  | 0, xs => some (0,xs)
  | _+1, [] => none
  | k+1, b :: xs => do
    let (x,rest) ← pullCell k xs
    return (b.toNat + 2*x,rest)

def pullCells (w : ℕ) : ℕ → List Bool → Option (List ℕ × List Bool)
  | 0, xs => some ([],xs)
  | n+1, xs => do
    let (x,ys) ← pullCell w xs
    let (words,rest) ← pullCells w n ys
    return (x :: words,rest)

private theorem pullCell_spec (w x : ℕ) (xs : List Bool) (hx : x < 2^w) :
    pullCell w (cellBits w x ++ xs) = some (x,xs) := by
  induction w generalizing x with
  | zero => have : x = 0 := by simp at hx; exact hx
            subst x; rfl
  | succ w ih =>
    have bits : cellBits (w+1) x = x.testBit 0 :: cellBits w (x/2) := by
      simp [cellBits, List.ofFn_succ, Nat.testBit_succ]
    have small : x/2 < 2^w := by rw [Nat.div_lt_iff_lt_mul (by decide), ← pow_succ]; exact hx
    have bit : (x.testBit 0).toNat = x%2 := by
      rw [Nat.testBit_zero]; by_cases h : x%2 = 1
      · simp [h]
      · simp [show x%2 = 0 by omega]
    simp only [bits, List.cons_append, pullCell, ih _ small, Option.bind_eq_bind,
      Option.bind_some, Option.pure_def, bit, Nat.mod_add_div]

theorem pullCells_spec (w : ℕ) (words : List ℕ) (xs : List Bool)
    (fit : ∀ x ∈ words, x < 2^w) :
    pullCells w words.length (flatBits w words ++ xs) = some (words,xs) := by
  induction words with
  | nil => rfl
  | cons x words ih =>
    simp only [List.forall_mem_cons] at fit
    rw [show flatBits w (x :: words) = cellBits w x ++ flatBits w words from rfl,
      List.append_assoc, List.length_cons, pullCells, pullCell_spec _ _ _ fit.1]
    simp [ih fit.2]

/-- The shape is the same one which drives `readBank`. Return its actual
    word counter and the untouched bit suffix, not a seek into a list. -/
def readPositioned (N : ℕ) (l : List ℕ) (w base : ℕ) (xs : List Bool) :
    Option (Bank N l × ℕ × List Bool) := do
  let payload ← (position w base xs).1
  let (words,rest) ← pullCells w (flatCount N l) payload
  let (bank,after) ← readBank N l ⟨words,0⟩
  return (bank,after.reads,rest)

private theorem pullCell_length {w x : ℕ} {xs rest : List Bool}
    (h : pullCell w xs = some (x,rest)) : rest.length + w = xs.length := by
  induction w generalizing x xs rest with
  | zero => simp [pullCell] at h; rw [← h.2, Nat.add_zero]
  | succ w ih =>
    cases xs with
    | nil => contradiction
    | cons b xs =>
      cases e : pullCell w xs with
      | none => simp [pullCell,e] at h
      | some p =>
        obtain ⟨y,ys⟩ := p
        simp [pullCell,e] at h
        rw [← h.2, ← Nat.add_assoc, ih e, List.length_cons]

private theorem pullCells_length {w n : ℕ} {xs rest : List Bool} {words : List ℕ}
    (h : pullCells w n xs = some (words,rest)) : rest.length + n*w = xs.length := by
  induction n generalizing xs words rest with
  | zero => simp [pullCells] at h; simp [h.2]
  | succ n ih =>
    cases e : pullCell w xs with
    | none => simp [pullCells,e] at h
    | some p =>
      obtain ⟨y,ys⟩ := p
      cases f : pullCells w n ys with
      | none => simp [pullCells,e,f] at h
      | some q =>
        obtain ⟨zs,z⟩ := q
        simp [pullCells,e,f] at h
        rw [← h.2, Nat.succ_mul, ← Nat.add_assoc, ih f, pullCell_length e]

/-- Even a partial last cell of an otherwise complete bank is rejected. -/
theorem readPositioned_short (w base : ℕ) (xs : List Bool)
    (short : xs.length < (base + flatCount N l)*w) :
    readPositioned N l w base xs = none := by
  have h := (position_spec w base xs).2.2
  split at h
  · cases e : pullCells w (flatCount N l) (xs.drop (base*w)) with
    | none => simp [readPositioned,h,e]
    | some p =>
      obtain ⟨words,rest⟩ := p
      have len := pullCells_length e
      rw [List.length_drop] at len
      rw [Nat.add_mul] at short
      omega
  · simp [readPositioned,h]

theorem readPositioned_written (bank : Bank N l) (a : Array ℕ) (w base : ℕ)
    (room : base + flatCount N l ≤ a.size) (fit : ∀ x ∈ flatWords bank, x < 2^w)
    (tail : List Bool) :
    let r := writeBank bank a base
    let xs := flatBits w r.data.toList ++ tail
    let rest := flatBits w (a.toList.drop r.next) ++ tail
    position w base xs = (some (flatBits w (flatWords bank) ++ rest), Position.cost w base) ∧
    readPositioned N l w base xs = some (bank,r.writes,rest) := by
  obtain ⟨data,_,ptr,count,_⟩ := writeBank_spec bank a base room
  have len : (a.toList.take base).length = base := List.length_take_of_le (by simp; omega)
  let rest := flatBits w (a.toList.drop (base + flatCount N l)) ++ tail
  have h := position_prefix w (a.toList.take base) (flatBits w (flatWords bank) ++ rest)
  rw [len] at h
  have got := pullCells_spec w (flatWords bank) rest fit
  rw [(flatCount_spec bank).1] at got
  have parsed := readBank_spec bank [] 0
  rw [List.append_nil, Nat.zero_add] at parsed
  dsimp only
  rw [ptr, data, List.toList_toArray, count]
  simp only [flatBits, List.flatMap_append, List.append_assoc]
  refine ⟨h, ?_⟩
  unfold readPositioned
  unfold rest flatBits at h got
  rw [h]
  simp [got, parsed]

/-- The offset can be computed from the size header without walking the
    compiled bank. This quantity, not its product with the bit width, is
    loaded into the outer loop. -/
def bankBase (N : ℕ) :=
  let r := synthesize N
  let p := r.value
  2*(1 <<< p.header.m) + 128*(p.header.k+1) + 2*r.cells + 8 + p.tapeBits

theorem bankBase_eq (large : 16 ≤ depth N) :
    bankBase N + bankWords (compile N (plan N)).bank = wordSlots N := by
  simp only [bankBase, wordSlots, Nat.shiftLeft_eq, one_mul]
  rw [synthesize_eq large]
  rfl

/-- Manuscript word-step charge for the actual positioner. The time
    bound even covers malformed workspaces. No charge for computing the
    supplied `base` or `w`, or for reading the payload, is included here. -/
theorem positioned_charge (large : 16 ≤ depth N) (xs : List Bool) :
    let w := (synthesize N).value.header.wordBits
    let d := Nat.log 2 N+1
    let base := bankBase N
    base < 2^w ∧ w < 2^w ∧ (position w base xs).2 ≤ Position.cost w base ∧
    Position.cost w base ≤ 2^26*N^8*d ∧ w*Position.cost w base ≤ 2^39*N^8*d^2 := by
  let w := (synthesize N).value.header.wordBits
  let d := Nat.log 2 N+1
  have bound : bankBase N ≤ wordSlots N := (bankBase_eq large) ▸ Nat.le_add_right _ _
  obtain ⟨cells,cap,bits⟩ := storage_spec large
  have width : w ≤ 4097*d := by
    have h := (widths large).2.2.2.2.2
    have e : (synthesize N).value.header.outBits = d := by rw [synthesize_eq large]
    rw [e] at h; exact h
  have base : bankBase N < 2^w := by unfold w; rw [synthesize_eq large]; exact bound.trans_lt cap
  have mul : bankBase N * w ≤ 2^23*N^8*d :=
    (Nat.mul_le_mul_right w bound).trans ((Nat.le_add_right _ _).trans bits)
  have pos : 0 < N := by have := base_size large; omega
  have np : 0 < N^8 := Nat.pow_pos pos
  have nd : N^8 ≤ N^8*d := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have fee : Position.cost w (bankBase N) ≤ 2^26*N^8*d := by
    rw [Position.cost, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (bankBase N) 4,
      Nat.mul_assoc, Nat.mul_assoc (2^26)]
    rw [Nat.mul_assoc (2^23)] at mul
    omega
  refine ⟨base,Nat.lt_two_pow_self,(position_spec _ _ _).2.1,fee,?_⟩
  refine (Nat.mul_le_mul width fee).trans ?_
  calc
    _ = (4097*2^26)*N^8*d^2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- Start at the first bit of the writer's full array, not at a sliced
    region. The end of the array need not be EOF. -/
theorem positioned_consume (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) (tail : List Bool) :
    let w := (synthesize N).value.header.wordBits
    let bank := (compile N (plan N)).bank
    let base := bankBase N
    let r := writeBank bank a base
    let xs := flatBits w r.data.toList ++ tail
    let rest := flatBits w (a.toList.drop r.next) ++ tail
    Position.Trace w (.words base xs) 0
      (some (flatBits w (flatWords bank) ++ rest), Position.cost w base) ∧
    (position w base xs).2 = Position.cost w base ∧ r.writes ≤ 1 + 10*N ∧
    (readPositioned N (plan N) w base xs).map (fun p => (Consumer.consume T b p.1,p.2)) =
      some (Consumer.consume T b bank,r.writes,rest) := by
  let bank := (compile N (plan N)).bank
  let w := (synthesize N).value.header.wordBits
  have eq : wordSlots N - bankWords bank = bankBase N := by
    rw [← bankBase_eq large]; exact Nat.add_sub_cancel _ _
  have room : bankBase N + flatCount N (plan N) ≤ a.size := by
    rw [allocated, ← bankBase_eq large]
    exact Nat.add_le_add_left ((flatCount_spec bank).1 ▸ flatWords_fit bank) _
  have fit : ∀ x ∈ flatWords bank, x < 2^w := by
    unfold w; rw [synthesize_eq large]
    simpa using (compiled_flat_bank large T b).2.2.1
  obtain ⟨pos,read⟩ := readPositioned_written bank a w (bankBase N) room fit tail
  have steps := (position_spec w (bankBase N)
    (flatBits w (writeBank bank a (bankBase N)).data.toList ++ tail)).1
  rw [pos] at steps
  have count := (compiled_writeBank large T b a allocated).2.2.1
  rw [eq] at count
  dsimp only
  rw [pos,read]
  exact ⟨steps,rfl,count,rfl⟩

/-- Use the converted MSB-first input and the actual fresh directory.
    Recover the ordered output including its color after serialization. -/
theorem positioned_emitTerm (large : 16 ≤ depth N) (a : Array ℕ) (allocated : a.size = wordSlots N)
    (xs : List Bool) (h : xs.length = indexBits N (plan N)) (tail : List Bool) :
    let bank := (compile N (plan N)).bank
    let w := (synthesize N).value.header.wordBits
    let r := writeBank bank a (bankBase N)
    let raw := flatBits w r.data.toList ++ tail
    let T := Systematic.full (build N).1 (valid large).le
    let t := emitTerm N large (index N xs h)
    (readPositioned N (plan N) w (bankBase N) raw).map (fun p =>
      let result := Consumer.consume T (read xs.reverse.toArray) p.1
      let out := Consumer.serialize (Nat.log 2 N+1) result.value
      (out.1,out.2.1.map readBack)) = some (t.1,t.2.1) := by
  let T := Systematic.full (build N).1 (valid large).le
  let b := read xs.reverse.toArray
  have e := (positioned_consume large T b a allocated tail).2.2.2
  have mapped := congrArg (Option.map (fun p =>
    let out := Consumer.serialize (Nat.log 2 N+1) p.1.value
    (out.1,out.2.1.map readBack))) e
  rw [Option.map_map, Option.map_some] at mapped
  refine mapped.trans ?_
  unfold b
  rw [read_eq xs h]
  exact congrArg some (Consumer.fresh_spec large (index N xs h)).2.1

/-- With the actual conversion pass, malformed indices give no output.
    On success this is the same array of ordered addresses and color as
    the existing binary decoder, even when the workspace has a tail. -/
theorem positioned_binary (large : 16 ≤ depth N) (a : Array ℕ) (allocated : a.size = wordSlots N)
    (xs tail : List Bool) :
    let p := (synthesize N).value
    let bank := (compile N (plan N)).bank
    let r := writeBank bank a (bankBase N)
    let raw := flatBits p.header.wordBits r.data.toList ++ tail
    let T := Systematic.full (build N).1 (valid large).le
    (convert p.tapeBits xs).value.bind (fun input =>
      (readPositioned N (plan N) p.header.wordBits (bankBase N) raw).map (fun q =>
        let result := Consumer.consume T (read input) q.1
        let out := Consumer.serialize (Nat.log 2 N+1) result.value
        (out.1,(out.2.1.map readBack).toArray))) =
      (fromBinary large xs).1.map (fun y => (y.1,(y.2.map readBack).toArray)) := by
  have len : (synthesize N).value.tapeBits = indexBits N (plan N) := by rw [synthesize_eq large]
  have spec := (fromBinary_spec large xs).1
  dsimp only
  rw [len, convert_spec]
  by_cases h : xs.length = indexBits N (plan N)
  · rw [dite_eq_left h] at spec
    obtain ⟨y,found,eq,_⟩ := spec
    rw [found, Option.map_some, eq]
    simp only [h, ↓reduceIte, Option.bind_some]
    have mapped := congrArg (Option.map (fun y => (y.1,y.2.toArray)))
      (positioned_emitTerm large a allocated xs h tail)
    rw [Option.map_map, Option.map_some] at mapped
    exact mapped
  · rw [dite_eq_right h] at spec
    rw [spec.1]
    simp [h]


end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
