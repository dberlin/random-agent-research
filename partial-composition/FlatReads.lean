module
public import FlatWrites

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

variable {N : ℕ} {l : List ℕ}

/-- A forward cursor. Each word read removes the head; there is no seek or
random indexing. A missing word halts the parser, rather than supplying zero. -/
structure HeadTape where
  pending : List ℕ
  reads : ℕ

def HeadTape.get : HeadTape → Option (ℕ × HeadTape)
  | ⟨[], _⟩ => none
  | ⟨x :: xs, m⟩ => some (x, ⟨xs, m+1⟩)

def collect {α : Type} (get : HeadTape → Option (α × HeadTape)) :
    ℕ → Array α → HeadTape → Option (Array α × HeadTape)
  | 0, a, t => some (a, t)
  | n+1, a, t => do
    let (x, t') ← get t
    collect get n (a.push x) t'

def readVector {α : Type} (get : HeadTape → Option (α × HeadTape)) (n : ℕ)
    (t : HeadTape) : Option (Vector α n × HeadTape) := do
  let (a, t') ← collect get n #[] t
  if h : a.size = n then some (⟨a, h⟩, t') else none

def nextParent (N : ℕ) (t : HeadTape) : Option (Parent N × HeadTape) := do
  let (rank, t) ← t.get
  let (slot, t) ← t.get
  let (low, t) ← readVector HeadTape.get (groups N) t
  return (⟨low, rank, slot⟩, t)

def readBank (N : ℕ) : (l : List ℕ) → HeadTape → Option (Bank N l × HeadTape)
  | [], t => do
    let (seed, t) ← t.get
    return (.seed seed, t)
  | _ :: l, t => do
    let (u, t) ← t.get
    let (w, t) ← t.get
    let (rows, t) ← readVector (nextParent N) (groups N ^ l.length) t
    let (old, t) ← readBank N l t
    return (.layer u w rows old, t)

private def ReadsOne {α : Type} (get : HeadTape → Option (α × HeadTape))
    (emit : α → List ℕ) : Prop :=
  ∀ x rest m, get ⟨emit x ++ rest, m⟩ = some (x, ⟨rest, m + (emit x).length⟩)

private theorem vector_ok {α : Type} {get : HeadTape → Option (α × HeadTape)}
    {emit : α → List ℕ} (hg : ReadsOne get emit) {n : ℕ} (v : Vector α n)
    (rest : List ℕ) (m : ℕ) :
    readVector get n ⟨v.toList.flatMap emit ++ rest, m⟩ =
      some (v, ⟨rest, m + (v.toList.flatMap emit).length⟩) := by
  have loop (xs : List α) (a : Array α) (k : ℕ) :
      collect get xs.length a ⟨xs.flatMap emit ++ rest, k⟩ =
        some ((a.toList ++ xs).toArray, ⟨rest, k + (xs.flatMap emit).length⟩) := by
    induction xs generalizing a k with
    | nil => simp [collect]
    | cons x xs ih =>
      simp only [List.flatMap_cons, List.length_cons, List.append_assoc, collect, hg x,
        Option.bind_eq_bind, Option.bind_some, ih, Array.toList_push, List.singleton_append,
        List.length_append, Nat.add_assoc]
  have hv := loop v.toList #[] m
  simp only [Vector.length_toList, List.nil_append, Vector.toArray_toList] at hv
  unfold readVector
  rw [hv]
  cases v with
  | mk a ha => simp [ha]

private theorem nextParent_ok : ReadsOne (nextParent N) record := by
  intro p rest m
  have read : ReadsOne HeadTape.get (fun x => [x]) := by intro x xs k; rfl
  have h := vector_ok read p.low rest (m+1+1)
  simp only [List.flatMap_singleton'] at h
  simp only [record, nextParent, List.cons_append, HeadTape.get, Option.bind_eq_bind,
    Option.bind_some, h, List.length_cons, Option.pure_def]
  rw [show m + 1 + 1 + p.low.toList.length = m + (p.low.toList.length + 1 + 1) by omega]

/-- The cursor advances by exactly the shape cost and leaves any suffix untouched. -/
theorem readBank_spec (bank : Bank N l) (rest : List ℕ) (m : ℕ) :
    readBank N l ⟨flatWords bank ++ rest, m⟩ = some (bank, ⟨rest, m + flatCount N l⟩) := by
  induction bank generalizing m with
  | seed => rfl
  | @layer t l u w rows old ih =>
    have hr := vector_ok nextParent_ok rows (flatWords old ++ rest) (m+1+1)
    have hlen := (flatCount_spec (Bank.layer (t := t) u w rows old)).1
    simp only [flatWords, List.length_cons, List.length_append, (flatCount_spec old).1] at hlen
    simp only [readBank, flatWords, List.cons_append, List.append_assoc, HeadTape.get,
      Option.bind_eq_bind, Option.bind_some, hr, ih, Option.pure_def]
    rw [show m + 1 + 1 + (rows.toList.flatMap record).length + flatCount N l =
      m + flatCount N (t :: l) by omega]

private def Enough {α : Type} (get : HeadTape → Option (α × HeadTape)) (n : ℕ) : Prop :=
  ∀ t x r, get t = some (x,r) → r.pending.length + n = t.pending.length

private theorem get_length : Enough HeadTape.get 1 := by
  rintro ⟨_ | ⟨y,ys⟩,m⟩ x r h
  · contradiction
  · simp [HeadTape.get] at h
    rw [← h.2]; rfl

private theorem vector_length {α : Type} {get : HeadTape → Option (α × HeadTape)}
    {n : ℕ} (hg : Enough get n) (k : ℕ) : Enough (readVector get k) (k*n) := by
  have loop (j : ℕ) (a : Array α) : Enough (collect get j a) (j*n) := by
    induction j generalizing a with
    | zero => intro t x r h; simp [collect] at h; rw [← h.2]; simp
    | succ j ih =>
      intro t x r h
      cases he : get t with
      | none => simp [collect, he] at h
      | some z =>
        obtain ⟨y,u⟩ := z
        simp [collect, he] at h
        have := ih _ _ _ _ h
        have := hg _ _ _ he
        rw [Nat.succ_mul]; omega
  intro t v r h
  cases he : collect get k #[] t with
  | none => simp [readVector, he] at h
  | some z =>
    obtain ⟨a,u⟩ := z
    by_cases ha : a.size = k
    · simp [readVector, he, ha] at h
      rw [← h.2]; exact loop _ _ _ _ _ he
    · simp [readVector, he, ha] at h

private theorem parent_length : Enough (nextParent N) (groups N + 2) := by
  intro t p r h
  cases e : t.get with
  | none => simp [nextParent, e] at h
  | some z =>
    obtain ⟨rank,u⟩ := z
    cases e' : u.get with
    | none => simp [nextParent, e, e'] at h
    | some z =>
      obtain ⟨slot,v⟩ := z
      cases er : readVector HeadTape.get (groups N) v with
      | none => simp [nextParent, e, e', er] at h
      | some z =>
        obtain ⟨low,w⟩ := z
        simp [nextParent, e, e', er] at h
        have h₁ := get_length _ _ _ e
        have h₂ := get_length _ _ _ e'
        have h₃ := vector_length get_length _ _ _ _ er
        rw [← h.2]; omega

/-- No truncated bank can be accepted, even when the missing values would
have been zero. -/
theorem readBank_short (t : HeadTape) (h : t.pending.length < flatCount N l) :
    readBank N l t = none := by
  induction l generalizing t with
  | nil =>
    obtain ⟨xs,m⟩ := t
    cases xs with
    | nil => rfl
    | cons => simp [flatCount] at h
  | cons j l ih =>
    cases e : t.get with
    | none => simp [readBank, e]
    | some z =>
      obtain ⟨u,t₁⟩ := z
      cases e' : t₁.get with
      | none => simp [readBank, e, e']
      | some z =>
        obtain ⟨w,t₂⟩ := z
        cases er : readVector (nextParent N) (groups N ^ l.length) t₂ with
        | none => simp [readBank, e, e', er]
        | some z =>
          obtain ⟨rows,t₃⟩ := z
          have h₁ := get_length _ _ _ e
          have h₂ := get_length _ _ _ e'
          have h₃ := vector_length parent_length _ _ _ _ er
          rw [flatCount] at h
          have hs : t₃.pending.length < flatCount N l := by omega
          simp [readBank, e, e', er, ih _ hs]

/-- Read the word stream left by the in-place writer, starting at the bank. -/
theorem readBank_written (bank : Bank N l) (a : Array ℕ) (base : ℕ)
    (room : base + flatCount N l ≤ a.size) :
    let r := writeBank bank a base
    readBank N l ⟨r.data.toList.drop base, 0⟩ =
      some (bank, ⟨a.toList.drop r.next, r.writes⟩) := by
  obtain ⟨data,_,ptr,writes,_⟩ := writeBank_spec bank a base room
  dsimp only
  have len : (a.toList.take base).length = base := List.length_take_of_le (by simp; omega)
  rw [data, List.toList_toArray, ptr, writes, List.drop_append_of_le_length (le_of_eq len.symm),
    List.drop_eq_nil_of_le (le_of_eq len), List.nil_append]
  simpa using readBank_spec bank (a.toList.drop (base + flatCount N l)) 0

/-- Starting at the reserved bank, the cursor charges exactly the writer's
store count. The consumer gets the original compiled data and counts. -/
theorem compiled_readBank (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) :
    let bank := (compile N (plan N)).bank
    let base := wordSlots N - bankWords bank
    let r := writeBank bank a base
    r.writes ≤ 1 + 10*N ∧
    (readBank N (plan N) ⟨r.data.toList.drop base, 0⟩).map
        (fun p => (Consumer.consume T b p.1, p.2)) =
      some (Consumer.consume T b bank, ⟨a.toList.drop r.next, r.writes⟩) := by
  let bank := (compile N (plan N)).bank
  let base := wordSlots N - bankWords bank
  obtain ⟨size, count, bound, ptr, safe, _⟩ := compiled_writeBank large T b a allocated
  have room : base + flatCount N (plan N) ≤ a.size := by
    rw [ptr, count, size] at safe
    exact safe.trans_eq allocated.symm
  refine ⟨bound, ?_⟩
  rw [readBank_written bank a base room]
  rfl

end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
