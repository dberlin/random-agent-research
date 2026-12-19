module

public import TMCalc

@[expose] public section
namespace Multi.TM

/-- Each word ends in a delimiter, including zero and the last word. -/
def pack : List ℕ → Bits
  | [] => []
  | n :: l => unary n ++ false :: pack l

@[simp] theorem pack_nil : pack [] = [] := rfl

theorem pack_bound (l : List ℕ) (k : ℕ) (h : ∀ i ∈ l, i ≤ k) :
    (pack l).length ≤ l.length * (k+1) := by
  induction l with
  | nil => simp
  | cons n l ih =>
    obtain ⟨hn, hl⟩ := List.forall_mem_cons.mp h
    specialize ih hl
    simp only [pack, List.length_append, unary_length, List.length_cons, Nat.succ_mul]
    omega

private theorem pack_drop_le (l : List ℕ) (i : ℕ) :
    (pack (l.drop i)).length ≤ (pack l).length := by
  induction l generalizing i with
  | nil => simp
  | cons n l ih =>
    cases i with
    | zero => simp
    | succ i =>
      specialize ih i
      simp only [List.drop_succ_cons, pack, List.length_append, List.length_cons]
      omega

variable {X : Type} {m : X → ℕ} {Γ : X → Store} {l : X → List ℕ} {a : X → ℕ}

theorem C.pack_cons (h : C m Γ (fun x => pack (l x))) (hu : U m Γ a) :
    C m Γ (fun x => pack (a x :: l x)) := by
  let s := fun x => unary (a x)
  let z := fun x i => unary i ++ false :: pack (l x)
  have hb := ((hu.bound.add h.bound).add (Bound.const 1)).pull (fun y : StepsOf s => y.1)
  have acc := C.acc (Γ := Γ) s z (hb.mono (by
    intro y
    have hi := y.2.isLt
    simp only [s, z, List.length_append, unary_length, List.length_cons] at hi ⊢
    omega))
  have step := (acc.cons true).congr (g := fun y => z y.1 (y.2.val+1))
    (fun y => by simp [z, unary_succ])
  exact (hu.bits.fold z (h.cons false) step).congr (fun x => by simp [z, pack])

private theorem run_bit (l : List ℕ) (i : ℕ) (hi : i ≤ l.head?.getD 0) :
    ((pack l).drop i).head? = some true ↔ i < l.head?.getD 0 := by
  cases l with
  | nil => simp
  | cons n l =>
    change i ≤ n at hi
    rw [List.head?_drop, pack]
    rcases hi.eq_or_lt with rfl | h
    · rw [List.getElem?_append_right (by simp)]
      simp
    · rw [List.getElem?_append_left (by simpa using h)]
      simp [unary, h]

/-- Stop advancing the accumulator at the first delimiter, then remove it. -/
private theorem pack_tail (h : C m Γ (fun x => pack (l x))) :
    C m Γ (fun x => pack (l x).tail) := by
  let s := fun x => pack (l x)
  let z := fun x i => (s x).drop (min i ((l x).head?.getD 0))
  have hb := h.bound.pull (fun y : StepsOf s => y.1)
  have acc := C.acc (Γ := Γ) s z (hb.mono (by intro y; simp [z, s]))
  have loop := h.fold z (h.congr (fun x => by simp [z, s])) (by
    refine (acc.cond (some true) acc.tail acc).congr ?_
    intro y
    simp only [z, s, run_bit _ _ (min_le_right ..), List.tail_drop]
    split <;> congr 1 <;> omega)
  refine loop.tail.congr ?_
  intro x
  dsimp only [z, s]
  cases l x with
  | nil => rfl
  | cons n t =>
    have hn : n ≤ (pack (n :: t)).length := by simp [pack]
    change ((pack (n :: t)).drop (min (pack (n :: t)).length n)).tail = pack t
    rw [min_eq_right hn, pack, List.drop_append_of_le_length (by simp)]
    simp [unary]

/-- A false marker freezes the count once the first delimiter has been read. -/
private def countRun (l : List ℕ) (i : ℕ) : Bits :=
  if i ≤ l.head?.getD 0 then unary i else false :: unary (l.head?.getD 0)

private theorem count_step (l : List ℕ) (i : ℕ) :
    (if (countRun l i).head? = some false then countRun l i
     else if ((pack l).drop i).head? = some true then true :: countRun l i
     else false :: countRun l i) = countRun l (i+1) := by
  by_cases hi : i ≤ l.head?.getD 0
  · have hm : (unary i).head? ≠ some false := by
      cases i with
      | zero => decide
      | succ i => simp [unary_succ]
    simp only [countRun, ite_eq_left hi, ite_eq_right hm, run_bit l i hi]
    rcases hi.eq_or_lt with he | ht
    · simp [he]
    · simp [ht, show i+1 ≤ l.head?.getD 0 from ht, unary_succ]
  · simp [countRun, hi, show ¬i+1 ≤ l.head?.getD 0 by omega]

private theorem pack_head (h : C m Γ (fun x => pack (l x))) :
    U m Γ (fun x => (l x).head?.getD 0) := by
  let s := fun x => pack (l x)
  let z := fun x => countRun (l x)
  have hb := h.bound.pull (fun y : StepsOf s => y.1)
  have acc := C.acc (Γ := Γ) s z (hb.mono (by
    intro y
    have hi := y.2.isLt
    dsimp only [s] at hi
    dsimp only [z, countRun]
    split <;> simp only [List.length_cons, unary_length] <;> omega))
  have step := acc.cond (some false) acc ((h.rest z).cond (some true) (acc.cons true) (acc.cons false))
  have loop := h.fold z (C.nil.congr (fun x => by simp [z, countRun, unary]))
    (step.congr (fun y => count_step (l y.1) y.2.val))
  refine loop.tail.congr ?_
  intro x
  dsimp only [z]
  cases l x with
  | nil => rfl
  | cons n t => simp [countRun, pack]

theorem C.unpack (h : C m Γ (fun x => pack (l x))) (hu : U m Γ a) :
    U m Γ (fun x => (l x)[a x]?.getD 0) := by
  let s := fun x => unary (a x)
  let z := fun x i => pack ((l x).drop i)
  have hb := h.bound.pull (fun y : StepsOf s => y.1)
  have acc := C.acc (Γ := Γ) s z (hb.mono (fun y => pack_drop_le (l y.1) y.2.val))
  have loop := hu.bits.fold z h ((pack_tail acc).congr (fun y => by simp [z]))
  exact (pack_head loop).congr (fun x => by simp [List.head?_drop])

end Multi.TM
