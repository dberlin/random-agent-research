module
public import IndexConversion

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

variable {N n : ℕ} {l : List ℕ}

/- Layers run from newest to oldest. A layer starts with its two widths.
   A parent occupies two pointers followed by one pointer per child. The
   shape comes from the synthesized plan, not a second table of offsets. -/
def record (p : Parent N) : List ℕ := p.rank :: p.slot :: p.low.toList

def flatWords : {l : List ℕ} → Bank N l → List ℕ
  | [], .seed a => [a]
  | _ :: _, .layer u w rows old => u :: w :: (rows.toList.flatMap record ++ flatWords old)

private theorem record_length (ps : List (Parent N)) :
    (ps.flatMap record).length = ps.length * (groups N + 2) := by
  induction ps with
  | nil => simp
  | cons p ps ih => simp only [List.flatMap_cons, List.length_append, ih, record,
      List.length_cons, Vector.length_toList, Nat.succ_mul]; omega

theorem flatWords_fit (bank : Bank N l) : (flatWords bank).length ≤ bankWords bank := by
  induction bank with
  | seed => simp [flatWords, bankWords]
  | layer u w rows old ih =>
    simp only [flatWords, bankWords, List.length_cons, List.length_append, record_length,
      Vector.length_toList, Vector.size, Nat.mul_add]
    omega

/-- Indexed reads through a single physical array, starting at a word offset. -/
def atWord (a : Array ℕ) (i : ℕ) := a[i]?.getD 0

def readParent (N : ℕ) (a : Array ℕ) (i : ℕ) : Parent N :=
  ⟨Vector.ofFn (fun j => atWord a (i + 2 + j.val)), atWord a i, atWord a (i+1)⟩

def unpackBank (N : ℕ) (a : Array ℕ) : (l : List ℕ) → ℕ → Bank N l
  | [], i => .seed (atWord a i)
  | _ :: l, i => .layer (atWord a i) (atWord a (i+1))
      (Vector.ofFn fun j => readParent N a (i + 2 + j.val * (groups N + 2)))
      (unpackBank N a l (i + 2 + groups N ^ l.length * (groups N + 2)))

private theorem atWord_prefix (pre xs : List ℕ) (j : ℕ) :
    atWord (pre ++ xs).toArray (pre.length + j) = xs[j]?.getD 0 := by
  rw [atWord, List.getElem?_toArray, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem readParent_record (pre tail : List ℕ) (p : Parent N) :
    readParent N (pre ++ (record p ++ tail)).toArray pre.length = p := by
  cases p with
  | mk low rank slot =>
    unfold readParent
    congr 1
    · apply Vector.ext
      intro j hj
      rw [Vector.getElem_ofFn, Nat.add_assoc, atWord_prefix]
      simp [record, Nat.add_comm 2 j, List.getElem?_append_left
        (show j < low.toList.length by simpa using hj), Vector.getElem?_eq_getElem hj]
    · simpa [record] using atWord_prefix pre (record (⟨low,rank,slot⟩ : Parent N) ++ tail) 0
    · rw [atWord_prefix]; simp [record]

private theorem readParent_offset (pre tail : List ℕ) (ps : List (Parent N)) (j : ℕ)
    (hj : j < ps.length) :
    readParent N (pre ++ (ps.flatMap record ++ tail)).toArray
      (pre.length + j * (groups N + 2)) = ps[j] := by
  induction ps generalizing pre j with
  | nil => simp at hj
  | cons p ps ih =>
    rw [List.flatMap_cons, List.append_assoc (record p)]
    cases j with
    | zero => simpa only [Nat.zero_mul, Nat.add_zero, List.getElem_cons_zero] using
        readParent_record pre (ps.flatMap record ++ tail) p
    | succ j =>
      have h := ih (pre ++ record p) j (by simpa using hj)
      rw [List.append_assoc, List.length_append,
        show (record p).length = groups N + 2 by simp [record]] at h
      rw [List.getElem_cons_succ, Nat.succ_mul, Nat.add_comm (j * _), ← Nat.add_assoc]
      exact h

/-- Recovery works at any base address and leaves an arbitrary suffix free. -/
theorem unpackBank_flatWords (bank : Bank N l) (pre tail : List ℕ) :
    unpackBank N (pre ++ (flatWords bank ++ tail)).toArray l pre.length = bank := by
  induction bank generalizing pre with
  | seed a =>
    rw [unpackBank]
    congr 1
    simpa [flatWords] using atWord_prefix pre (flatWords (Bank.seed (N := N) a) ++ tail) 0
  | @layer t l u w rows old ih =>
    rw [unpackBank]
    congr 1
    · simpa [flatWords] using atWord_prefix pre
        (flatWords (Bank.layer (t := t) u w rows old) ++ tail) 0
    · rw [atWord_prefix]; simp [flatWords]
    · apply Vector.ext
      intro j hj
      rw [Vector.getElem_ofFn]
      have h := readParent_offset (pre ++ [u,w]) (flatWords old ++ tail) rows.toList j
        (by simpa using hj)
      simpa only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.cons_append, List.nil_append, Vector.getElem_toList, flatWords] using h
    · have h := ih (pre ++ [u,w] ++ rows.toList.flatMap record)
      rw [List.length_append, List.length_append, record_length, Vector.length_toList,
        show [u,w].length = 2 from rfl] at h
      simpa only [List.append_assoc, List.cons_append, List.nil_append, flatWords] using h

theorem flatWords_width (bank : Bank N l) {limit cap : ℕ} (ht : InTape limit bank)
    (hw : Consumer.Widths cap bank) (hlim : limit < 2^cap) :
    ∀ a ∈ flatWords bank, a < 2^cap := by
  have hcap := Nat.lt_two_pow_self (n := cap)
  induction bank with
  | seed a =>
    simp only [InTape] at ht
    simp only [flatWords, List.mem_singleton]
    rintro _ rfl
    omega
  | @layer t l u w rows old ih =>
    rw [InTape] at ht
    rw [Consumer.Widths] at hw
    intro a ha
    simp only [flatWords, List.mem_cons, List.mem_append, List.mem_flatMap] at ha
    rcases ha with rfl | rfl | ⟨p,hp,ha⟩ | h
    · omega
    · omega
    · obtain ⟨i,hi,he⟩ := List.getElem_of_mem hp
      rw [Vector.getElem_toList] at he
      subst p
      have hb := ht.2 ⟨i,by simpa using hi⟩
      simp only [record, List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact lt_of_le_of_lt (Nat.le_of_add_right_le hb.2.1) hlim
      · exact lt_of_le_of_lt (Nat.le_of_add_right_le hb.1) hlim
      · obtain ⟨j,hj,he⟩ := List.getElem_of_mem ha
        rw [Vector.getElem_toList] at he
        rw [← he]
        exact lt_of_le_of_lt (Nat.le_of_add_right_le (hb.2.2 ⟨j,by simpa using hj⟩)) hlim
    · exact ih ht.1 hw.1 a h

/-- The compiled pointer data fit the reserved bank, with every entry in
    the common word alphabet. Reading the contiguous array gives the same
    consumer result, including all three observations. -/
theorem compiled_flat_bank (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool) :
    let bank := (compile N (plan N)).bank
    let a := (flatWords bank).toArray
    a.size ≤ wordSlots N ∧ a.size < 2^(2*groups N+1) ∧
      (∀ x ∈ a, x < 2^(2*groups N+1)) ∧
      Consumer.consume T b (unpackBank N a (plan N) 0) = Consumer.consume T b bank := by
  let bank := (compile N (plan N)).bank
  have hsize : bankWords bank ≤ wordSlots N := by
    dsimp only [wordSlots]
    rw [synthesize_eq large]
    exact Nat.le_add_left _ _
  have fit := (flatWords_fit bank).trans hsize
  obtain ⟨ht,hw,hbig⟩ := Consumer.compiled_safe large
  have htape := (widths large).2.2.2.2.1
  rw [synthesize_eq large] at htape
  have hval := flatWords_width bank ht hw (htape.trans_lt hbig)
  have hrecover : unpackBank N (flatWords bank).toArray (plan N) 0 = bank := by
    simpa using unpackBank_flatWords bank [] []
  refine ⟨by simpa using fit, by simpa using fit.trans_lt (storage_spec large).2.1, ?_, ?_⟩
  · simpa using hval
  · exact congrArg (Consumer.consume T b) hrecover

end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
