module
public import DecoderPosition

@[expose] public section
namespace PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion

/- Each cell is read low bit first. Writes are output events: the list of
   written cells belongs to the trace, not to a random-access register. A
   failed run discards its staged prefix. The parser has not yet run. -/
namespace Staging

inductive PC where
  | words (n : ℕ) (xs : List Bool)
  | decWord (n : ℕ) (xs : List Bool)
  | reset (n : ℕ) (xs : List Bool)
  | clear (n j : ℕ) (xs : List Bool)
  | bits (n j x : ℕ) (xs : List Bool)
  | eof (n j x : ℕ) (xs : List Bool)
  | load (n j x : ℕ) (xs : List Bool)
  | shift (n j x y : ℕ) (xs : List Bool)
  | add (n j x y : ℕ) (xs : List Bool)
  | move (n j x : ℕ) (xs : List Bool)
  | inc (n j x : ℕ) (xs : List Bool)
  | emit (n x : ℕ) (xs : List Bool)

inductive Action where
  | more (s : PC)
  | write (x : ℕ) (s : PC)
  | halt (rest : Option (List Bool))

/-- Fixed-width shift and addition. Each transition is one test, transfer,
    head movement, register assignment or arithmetic operation. -/
def step (w : ℕ) : PC → Action
  | .words 0 xs => .halt (some xs)
  | .words (n+1) xs => .more (.decWord (n+1) xs)
  | .decWord n xs => .more (.reset (n-1) xs)
  | .reset n xs => .more (.clear n 0 xs)
  | .clear n j xs => .more (.bits n j 0 xs)
  | .bits n j x xs => if j < w then .more (.eof n j x xs) else .more (.emit n x xs)
  | .eof _ _ _ [] => .halt none
  | .eof n j x (b :: xs) => .more (.load n j x (b :: xs))
  | .load n j x xs => .more (.shift n j x (xs.headD false).toNat xs)
  | .shift n j x y xs => .more (.add n j x ((y <<< j) % 2^w) xs)
  | .add n j x y xs => .more (.move n j ((x+y) % 2^w) xs)
  | .move n j x xs => .more (.inc n j x xs.tail)
  | .inc n j x xs => .more (.bits n (j+1) x xs)
  | .emit n x xs => .write x (.words n xs)

abbrev Output := Option (List ℕ × List Bool)

def prepend (x : ℕ) (o : Output) : Output := o.map fun p => (x :: p.1,p.2)

inductive Trace (w : ℕ) : PC → ℕ → Output → Prop where
  | halt {s rest} (h : step w s = .halt rest) : Trace w s 1 (rest.map ([], ·))
  | more {s s' t o} (h : step w s = .more s') (next : Trace w s' t o) : Trace w s (t+1) o
  | write {s s' t x o} (h : step w s = .write x s') (next : Trace w s' t o) :
      Trace w s (t+1) (prepend x o)

theorem Trace.unique {w s t u a b} (h : Trace w s t a) (g : Trace w s u b) :
    t = u ∧ a = b := by
  induction h generalizing u b with
  | halt he => cases g with
    | halt he' => rw [he] at he'; cases he'; exact ⟨rfl,rfl⟩
    | more he' _ | write he' _ => rw [he] at he'; contradiction
  | more he _ ih => cases g with
    | more he' next => rw [he] at he'; cases he'; obtain ⟨rfl,rfl⟩ := ih next; exact ⟨rfl,rfl⟩
    | halt he' | write he' _ => rw [he] at he'; contradiction
  | write he _ ih => cases g with
    | write he' next => rw [he] at he'; cases he'; obtain ⟨rfl,rfl⟩ := ih next; exact ⟨rfl,rfl⟩
    | halt he' | more he' _ => rw [he] at he'; contradiction

private theorem read_bit {w j x : ℕ} (n : ℕ) (xs : List Bool) (b : Bool)
    (hj : j < w) (hx : x < 2^j) {t o}
    (cont : Trace w (.bits n (j+1) (x + b.toNat*2^j) xs) t o) :
    Trace w (.bits n j x (b :: xs)) (t+7) o := by
  have le : 2^(j+1) ≤ (2:ℕ)^w := Nat.pow_le_pow_right (by decide) hj
  rw [pow_succ] at le
  have hb : b.toNat*2^j ≤ 2^j := by cases b <;> simp
  have shift := Nat.mod_eq_of_lt (show b.toNat*2^j < 2^w by omega)
  have add := Nat.mod_eq_of_lt (show x + b.toNat*2^j < 2^w by omega)
  refine Trace.more (s' := .eof n j x (b :: xs)) (by simp [step,hj]) (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl (.more rfl ?_))))))
  simpa only [List.headD_cons, Nat.shiftLeft_eq, shift, add, List.tail_cons] using cont

private theorem cell_ok {w n k j x v : ℕ} {xs ys : List Bool} {t o}
    (len : j+k = w) (hx : x < 2^j) (h : pullCell k xs = some (v,ys))
    (cont : Trace w (.words n ys) t o) :
    Trace w (.bits n j x xs) (t+7*k+2) (prepend (x+v*2^j) o) := by
  induction k generalizing x j v xs with
  | zero =>
    simp [pullCell] at h
    obtain ⟨rfl,rfl⟩ := h
    have e : j = w := by omega
    simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
    exact Trace.more (s' := .emit n x xs) (by simp [step,e]) (.write rfl cont)
  | succ k ih =>
    cases xs with
    | nil => contradiction
    | cons b xs =>
      cases e : pullCell k xs with
      | none => simp [pullCell,e] at h
      | some p =>
        obtain ⟨u,zs⟩ := p
        simp [pullCell,e] at h
        obtain ⟨rfl,rfl⟩ := h
        have hb : b.toNat*2^j ≤ 2^j := by cases b <;> simp
        have hi := ih (x := x + b.toNat*2^j) (j := j+1) (by omega)
          (by rw [pow_succ]; omega) e
        rw [show t+7*(k+1)+2 = t+7*k+2+7 by omega,
          show x + (b.toNat + 2*u)*2^j = x+b.toNat*2^j+u*2^(j+1) by ring]
        exact read_bit n xs b (by omega) hx hi

private theorem cell_short {w k j x : ℕ} (n : ℕ) {xs : List Bool}
    (len : j+k = w) (hx : x < 2^j) (h : pullCell k xs = none) :
    ∃ t, t ≤ 7*k+2 ∧ Trace w (.bits n j x xs) t none := by
  induction k generalizing x j xs with
  | zero => contradiction
  | succ k ih =>
    cases xs with
    | nil => exact ⟨2,by omega,Trace.more (s' := .eof n j x []) (by simp [step,show j < w by omega]) (Trace.halt (rest := none) rfl)⟩
    | cons b xs =>
      have he : pullCell k xs = none := by
        cases e : pullCell k xs with
        | none => rfl
        | some p => simp [pullCell,e] at h
      have hb : b.toNat*2^j ≤ 2^j := by cases b <;> simp
      obtain ⟨t,ht,run⟩ := ih (x := x+b.toNat*2^j) (j := j+1) (by omega)
        (by rw [pow_succ]; omega) he
      exact ⟨t+7,by omega,read_bit n xs b (by omega) hx run⟩

def cost (w n : ℕ) := n*(7*w+6)+1

/-- All inputs: stop on truncation, with exact cost for a complete payload. -/
theorem stage (w n : ℕ) (xs : List Bool) :
    ∃ t, t ≤ cost w n ∧ (pullCells w n xs ≠ none → t = cost w n) ∧
      Trace w (.words n xs) t (pullCells w n xs) := by
  induction n generalizing xs with
  | zero => exact ⟨1,by simp [cost],fun _ => by simp [cost],Trace.halt (rest := some xs) rfl⟩
  | succ n ih =>
    cases e : pullCell w xs with
    | none =>
      obtain ⟨t,ht,run⟩ := cell_short (w := w) (j := 0) (x := 0) n (by simp) (by decide) e
      refine ⟨t+4,by unfold cost; rw [Nat.succ_mul n]; omega,?_,?_⟩
      · simp [pullCells,e]
      · simp only [pullCells,e,Option.bind_eq_bind,Option.bind_none]
        exact .more rfl (.more rfl (.more rfl (.more rfl run)))
    | some p =>
      obtain ⟨x,ys⟩ := p
      obtain ⟨t,ht,eq,run⟩ := ih ys
      have start := cell_ok (x := 0) (j := 0) (by simp) (by decide) e run
      simp only [pow_zero, Nat.mul_one, Nat.zero_add] at start
      refine ⟨t+7*w+2+4,by unfold cost at ht ⊢; rw [Nat.succ_mul n]; omega,?_,?_⟩
      · intro h
        have good : pullCells w n ys ≠ none := by intro hz; simp [pullCells,e,hz] at h
        rw [eq good]; unfold cost; ring
      · have out : pullCells w (n+1) xs = prepend x (pullCells w n ys) := by
          cases q : pullCells w n ys <;> simp [pullCells,e,q,prepend]
        rw [out]
        exact .more rfl (.more rfl (.more rfl (.more rfl start)))

theorem written (w : ℕ) (words : List ℕ) (tail : List Bool) (fit : ∀ x ∈ words, x < 2^w) :
    Trace w (.words words.length (flatBits w words ++ tail)) (cost w words.length)
      (some (words,tail)) := by
  obtain ⟨t,_,eq,run⟩ := stage w words.length (flatBits w words ++ tail)
  rw [pullCells_spec _ _ _ fit] at eq run
  rw [eq (by simp)] at run
  exact run

end Staging

/-- Compose the actual positioner with the staged output trace of the
    compiled writer. The untouched suffix need not be empty. -/
theorem staged_bank {N : ℕ} (large : 16 ≤ depth N) (T : OrderedFiber.Table N) (b : ℕ → Bool)
    (a : Array ℕ) (allocated : a.size = wordSlots N) (tail : List Bool) :
    let w := (synthesize N).value.header.wordBits
    let bank := (compile N (plan N)).bank
    let base := bankBase N
    let r := writeBank bank a base
    let xs := flatBits w r.data.toList ++ tail
    let rest := flatBits w (a.toList.drop r.next) ++ tail
    let payload := flatBits w (flatWords bank) ++ rest
    Position.Trace w (.words base xs) 0 (some payload, Position.cost w base) ∧
    Staging.Trace w (.words (flatCount N (plan N)) payload) (Staging.cost w r.writes)
      (some (flatWords bank,rest)) ∧ r.writes < 2^w ∧ r.writes ≤ 1+10*N ∧
    (readPositioned N (plan N) w base xs).map (fun p => (Consumer.consume T b p.1,p.2)) =
      some (Consumer.consume T b bank,r.writes,rest) := by
  intro w bank base r xs rest payload
  obtain ⟨hp,_,size,read⟩ := positioned_consume large T b a allocated tail
  have eq : wordSlots N - bankWords bank = base := by
    rw [← bankBase_eq large]; exact Nat.add_sub_cancel _ _
  have count := (compiled_writeBank large T b a allocated).2.1
  rw [eq] at count
  have len : (flatWords bank).length = r.writes := (flatCount_spec bank).1.trans count.symm
  have fit : ∀ x ∈ flatWords bank, x < 2^w := by
    unfold w; rw [synthesize_eq large]
    simpa using (compiled_flat_bank large T b).2.2.1
  refine ⟨hp,?_,?_,size,read⟩
  · have run := Staging.written w (flatWords bank) rest fit
    rw [len] at run
    rw [← show r.writes = flatCount N (plan N) from count]
    exact run
  · have le : r.writes ≤ wordSlots N := by
      rw [← bankBase_eq large, ← len]
      exact (flatWords_fit bank).trans (Nat.le_add_left _ _)
    unfold w; rw [synthesize_eq large]
    exact le.trans_lt (storage_spec large).2.1

end PartialComposition.Secret.Linear.Sweep.BitTime.Addresses.StageSynthesis.IndexConversion
