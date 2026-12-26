module
public import FlatBank

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

variable {N : ℕ} {l : List ℕ}

/-- The next physical address and an observation counting successful stores.
    On exhaustion neither advances; `writeBank_spec` rules out exhaustion. -/
structure FlatWriter where
  data : Array ℕ
  next : ℕ
  writes : ℕ

def FlatWriter.put (s : FlatWriter) (x : ℕ) : FlatWriter :=
  if h : s.next < s.data.size then
    ⟨s.data.set s.next x h, s.next + 1, s.writes + 1⟩
  else s

def FlatWriter.parent (s : FlatWriter) (p : Parent N) : FlatWriter :=
  p.low.foldl FlatWriter.put ((s.put p.rank).put p.slot)

/-- Traverse the actual vectors, newest layer first. No intermediate records,
    flattened list, size pass or output allocation are used by the writer. -/
def FlatWriter.fill : {l : List ℕ} → Bank N l → FlatWriter → FlatWriter
  | [], .seed a, s => s.put a
  | _ :: _, .layer u w rows old, s =>
    FlatWriter.fill old (rows.foldl FlatWriter.parent ((s.put u).put w))

def writeBank (bank : Bank N l) (a : Array ℕ) (base : ℕ) : FlatWriter :=
  FlatWriter.fill bank ⟨a, base, 0⟩

/-- Exact number of word stores from the shape alone, including the seed. -/
def flatCount (N : ℕ) : List ℕ → ℕ
  | [] => 1
  | _ :: l => 2 + groups N ^ l.length * (groups N + 2) + flatCount N l

theorem flatCount_spec (bank : Bank N l) :
    (flatWords bank).length = flatCount N l ∧ flatCount N l ≤ 1 + 5*lookups N l := by
  induction bank with
  | seed => simp [flatWords, flatCount, lookups]
  | @layer t l u w rows old ih =>
    have recLen (p : Parent N) : (record p).length = groups N + 2 := by simp [record]
    have pos : 0 < groups N := Nat.two_pow_pos _
    have one : 0 < groups N ^ l.length := Nat.pow_pos pos
    have many := Nat.le_mul_of_pos_right (groups N ^ l.length) pos
    simp only [flatWords, List.length_cons, List.length_append, List.length_flatMap, recLen,
      List.map_const', List.sum_replicate_nat, Vector.length_toList, ih.1, flatCount, lookups,
      pow_succ, Nat.mul_add]
    omega

private theorem fill_fold (bank : Bank N l) (s : FlatWriter) :
    FlatWriter.fill bank s = (flatWords bank).foldl FlatWriter.put s := by
  induction bank generalizing s with
  | seed => rfl
  | layer u w rows old ih =>
    simp only [FlatWriter.fill, ih, flatWords, List.foldl_cons, List.foldl_append,
      List.foldl_flatMap, record, Vector.foldl_toList]
    rfl

private theorem put_fold (xs pre tail : List ℕ) (n : ℕ) (room : xs.length ≤ tail.length) :
    xs.foldl FlatWriter.put ⟨(pre ++ tail).toArray, pre.length, n⟩ =
      ⟨(pre ++ (xs ++ tail.drop xs.length)).toArray, pre.length + xs.length, n + xs.length⟩ := by
  induction xs generalizing pre tail n with
  | nil => simp
  | cons x xs ih =>
    cases tail with
    | nil => simp at room
    | cons y ys =>
      have hi : pre.length < (pre ++ y :: ys).toArray.size := by simp
      have store : (pre ++ y :: ys).toArray.set pre.length x hi =
          ((pre ++ [x]) ++ ys).toArray := by
        apply Array.toList_inj.mp
        rw [Array.toList_set, List.toList_toArray, List.toList_toArray,
          List.set_append_right _ _ (le_refl _), Nat.sub_self, List.append_assoc]
        rfl
      have step : FlatWriter.put ⟨(pre ++ y :: ys).toArray, pre.length, n⟩ x =
          ⟨((pre ++ [x]) ++ ys).toArray, (pre ++ [x]).length, n+1⟩ := by
        simp only [FlatWriter.put, dite_eq_left hi, store, List.length_append, List.length_singleton]
      rw [List.foldl_cons, step, ih _ _ _ (by simpa using room)]
      simp [Nat.add_assoc, Nat.add_comm 1]

/-- An arbitrary buffer and origin. Both the prefix and unused tail retain
    their original contents, regardless of the values in the overwritten gap. -/
theorem writeBank_spec (bank : Bank N l) (a : Array ℕ) (base : ℕ)
    (room : base + flatCount N l ≤ a.size) :
    let r := writeBank bank a base
    r.data = (a.toList.take base ++ (flatWords bank ++ a.toList.drop (base + flatCount N l))).toArray ∧
    r.data.size = a.size ∧ r.next = base + flatCount N l ∧ r.writes = flatCount N l ∧
    (∀ j < r.writes, base + j < a.size ∧ r.data[base+j]? = (flatWords bank)[j]?) ∧
    unpackBank N r.data l base = bank := by
  have len := (flatCount_spec bank).1
  have pre : (a.toList.take base).length = base := List.length_take_of_le (by simp; omega)
  have h := put_fold (flatWords bank) (a.toList.take base) (a.toList.drop base) 0
    (by rw [List.length_drop, len, Array.length_toList]; omega)
  rw [List.take_append_drop, Array.toArray_toList, pre, List.drop_drop, len, Nat.zero_add] at h
  dsimp only [writeBank]
  rw [fill_fold, h]
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
  · simp only [List.size_toArray, List.length_append, pre, len, List.length_drop, Array.length_toList]
    omega
  · intro j hj
    change j < flatCount N l at hj
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_toArray, List.getElem?_append_right (by rw [pre]; omega), pre,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by omega)]
  · have recov := unpackBank_flatWords bank (a.toList.take base)
      (a.toList.drop (base + flatCount N l))
    rw [pre] at recov
    exact recov

/-- Use the final bank reservation of the synthesized workspace. Only the
    newly stored words must fit the alphabet; other regions are unrestricted.
    The bound counts stores, not all loop operations or the cost of unpacking. -/
theorem compiled_writeBank (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) :
    let bank := (compile N (plan N)).bank
    let base := wordSlots N - bankWords bank
    let r := writeBank bank a base
    let loaded := unpackBank N r.data (plan N) base
    r.data.size = wordSlots N ∧ r.writes = flatCount N (plan N) ∧ r.writes ≤ 1 + 10*N ∧
    r.next = base + r.writes ∧ r.next ≤ r.data.size ∧ r.next < 2^(2*groups N+1) ∧
    (∀ j < r.writes, base+j < r.data.size ∧ base+j < 2^(2*groups N+1) ∧
      atWord r.data (base+j) < 2^(2*groups N+1)) ∧
    InTape (indexBits N (plan N)) loaded ∧ Consumer.Widths (2*groups N+1) loaded ∧
    Consumer.consume T b loaded = Consumer.consume T b bank := by
  let bank := (compile N (plan N)).bank
  let base := wordSlots N - bankWords bank
  have reserve : bankWords bank ≤ wordSlots N := by
    dsimp only [wordSlots]
    rw [synthesize_eq large]
    exact Nat.le_add_left _ _
  obtain ⟨len,count⟩ := flatCount_spec bank
  have room : base + flatCount N (plan N) ≤ a.size := by
    have := flatWords_fit bank
    unfold base
    omega
  obtain ⟨_,size,ptr,writes,access,load⟩ := writeBank_spec bank a base room
  have limit := (storage_spec large).2.1
  have fit : Fits N (plan N) := (plan_spec large).2.2.2.2.2.1.le
  obtain ⟨lo,hi⟩ := lookup_bound large fit
  obtain ⟨_,_,valid,_⟩ := compiled_flat_bank large T b
  have vals : ∀ x ∈ flatWords bank, x < 2^(2*groups N+1) := by simpa using valid
  obtain ⟨safe,wide,_⟩ := Consumer.compiled_safe large
  have cap : a.size < 2^(2*groups N+1) := by rw [allocated]; exact limit
  dsimp only
  rw [load, size, ptr, writes]
  refine ⟨allocated, rfl, by omega, rfl, room, room.trans_lt cap, ?_, safe, wide, rfl⟩
  intro j hj
  obtain ⟨addr,eq⟩ := access j (by rw [writes]; exact hj)
  have jlt : j < (flatWords bank).length := by rw [len]; exact hj
  refine ⟨addr, addr.trans cap, ?_⟩
  rw [atWord, eq, List.getElem?_eq_getElem jlt]
  exact vals _ (List.getElem_mem jlt)


end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
