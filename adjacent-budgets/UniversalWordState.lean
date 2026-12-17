module
public import StackCode
public import Runtime

@[expose] public section
namespace Adjacent.StackCode.UniversalWord
open Machine
noncomputable section

/-- The length delimiter makes the fields independently readable even when
any of the stacks contains an arbitrary run of ones. -/
def field (a b : Bits) : Bits := unary a.length ++ false :: (a ++ b)

def strip (w : Bits) := if w.headD false then w.tail else w

theorem strip_bound (i : ℕ) (w : Bits) : (strip^[i] w).length ≤ w.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    unfold strip at *
    split
    · rw [List.length_tail]; omega
    · exact ih

def scan (w : Bits) := strip^[w.length] w

theorem strip_delim (k i : ℕ) (w : Bits) (hk : k ≤ i) :
    strip^[i] (unary k ++ false :: w) = false :: w := by
  induction k generalizing i with
  | zero =>
    change strip^[i] (false :: w) = _
    exact Function.iterate_fixed (f := strip) (x := false :: w) rfl i
  | succ k ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [Function.iterate_succ_apply]
      simp only [unary, List.replicate_succ, List.cons_append]
      exact ih i (by omega)

@[simp] theorem scan_field (a b : Bits) : scan (field a b) = false :: (a ++ b) := by
  apply strip_delim
  simp [field, unary]

def first (w : Bits) := (scan w).tail.take (w.length - (scan w).length)
def rest (w : Bits) := (scan w).tail.drop (w.length - (scan w).length)

theorem width_field (a b : Bits) : (field a b).length - (scan (field a b)).length = a.length := by
  rw [scan_field]; simp [field, unary]

@[simp] theorem first_field (a b : Bits) : first (field a b) = a := by
  rw [first, width_field, scan_field]; exact List.take_left

@[simp] theorem rest_field (a b : Bits) : rest (field a b) = b := by
  rw [rest, width_field, scan_field]; exact List.drop_left

def pack (z : State) := field (unary z.pc) (field (unary z.used)
  (field (z.stack 0) (field (z.stack 1) (field (z.stack 2) (z.stack 3)))))

def unpack (w : Bits) : State :=
  let s := rest (rest w)
  ⟨(first w).length, (first (rest w)).length,
    ![first s, first (rest s), first (rest (rest s)), rest (rest (rest s))]⟩

@[simp] theorem unpack_pack (z : State) : unpack (pack z) = z := by
  have h : ![z.stack 0, z.stack 1, z.stack 2, z.stack 3] = z.stack := by
    funext i; fin_cases i <;> rfl
  simp [pack, unpack, h, unary]

def advance (p : ℕ) (tape : ℕ → Bool) (w : Bits) := pack (step p tape (unpack w))

theorem simulation (p n : ℕ) (x : Bits) (tape : ℕ → Bool) (t : ℕ) :
    (advance p tape)^[t] (pack (start n x)) = pack (execute p n x tape t) := by
  unfold execute
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', advance, unpack_pack]

/-- A linear bound for *every* intermediate encoded configuration, including
initial and halted states. Neither successful parsing nor halting is required. -/
theorem simulation_bound (p n : ℕ) (x : Bits) (tape : ℕ → Bool) {i t : ℕ} (hi : i ≤ t) :
    ((advance p tape)^[i] (pack (start n x))).length ≤ 16 * (p+n+x.length+t+1) := by
  rw [simulation]
  obtain ⟨a,b,c⟩ := Runtime.state_input p n x tape i
  have h0 := c 0
  have h1 := c 1
  have h2 := c 2
  have h3 := c 3
  simp only [pack, field, unary, List.length_append, List.length_replicate, List.length_cons]
  omega

def feed (x : Bits) (i : ℕ) : Bool := x[i]?.getD false

@[simp] theorem tape_get (x : Bits) : tapeOf x.get = feed x := by
  funext i; by_cases hi : i < x.length <;> simp [tapeOf, feed, hi]

theorem front_take (x : Bits) (k : ℕ) (hk : k ≤ x.length) :
    List.ofFn (front k (tapeOf x.get)) = x.take k := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hk]
  intro i hi _
  rw [List.length_ofFn] at hi
  simp [front, feed, List.getElem?_eq_getElem (hi.trans_le hk)]

def literal (i : ℕ) (b : Bool) := variableCode i ++ (if b then [] else [true,false]) ++ [false,false]

theorem constrain_eq (x : Bits) (k : ℕ) : constrain x k =
    (List.range x.length).flatMap (fun i => literal (k+i) (feed x i)) := by
  induction x generalizing k with
  | nil => simp [constrain]
  | cons b x ih =>
    rw [constrain, ih, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp [literal, feed, Nat.add_assoc, Nat.add_comm 1]
    rfl

theorem tag_eq (s : ℕ) (y : Bits) (hy : y.length < s) :
    List.ofFn (tag s y) = y ++ true :: List.replicate (s - y.length - 1) false := by
  apply List.ext_getElem
  · simp; omega
  intro i _ hi
  rw [List.getElem_ofFn]
  by_cases h : i < y.length
  · rw [List.getElem_append_left h]; simp [tag, h.ne, List.getElem?_eq_getElem h]
  rw [List.getElem_append_right (Nat.le_of_not_lt h)]
  by_cases e : i = y.length
  · subst i; simp [tag]
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i - y.length ≠ 0)
  simp [tag, e, List.getElem?_eq_none (Nat.le_of_not_lt h), hj]

#print axioms simulation
#print axioms simulation_bound
#print axioms constrain_eq
#print axioms tag_eq
end
end Adjacent.StackCode.UniversalWord
