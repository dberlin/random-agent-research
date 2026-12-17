module
public import UniversalWordState
public import Compute

@[expose] public section
namespace Adjacent.StackCode.SatWord
open UniversalWord

theorem parse_eq (xs : Bits) (k : ℕ) : Compute.unary xs k =
    if UniversalWord.scan xs = [] then none else some (k + (xs.length - (UniversalWord.scan xs).length), (UniversalWord.scan xs).tail) := by
  induction xs generalizing k with
  | nil => rfl
  | cons b xs ih =>
    cases b
    · have e : UniversalWord.scan (false :: xs) = false :: xs :=
        Function.iterate_fixed (f := strip) (x := false :: xs) rfl _
      simp [Compute.unary, e]
    · have e : UniversalWord.scan (true :: xs) = UniversalWord.scan xs := by
        rw [UniversalWord.scan, List.length_cons, Function.iterate_succ_apply]; rfl
      rw [Compute.unary, ih, e, List.length_cons]
      have h : (UniversalWord.scan xs).length ≤ xs.length := strip_bound _ _
      rw [show k + 1 + (xs.length - (UniversalWord.scan xs).length) =
        k + (xs.length + 1 - (UniversalWord.scan xs).length) by omega]

/-- Store the remaining stream first and the operand stack second. Exhaustion
freezes the stack. A malformed operation instead clears both fields. -/
def next (z : Bits) : Bits → Bits → Bits
  | [], st => field [] st
  | false :: op :: xs, a :: b :: st => field xs ((if op then a || b else a && b) :: st)
  | true :: false :: xs, a :: st => field xs ((!a) :: st)
  | true :: true :: xs, st =>
    match Compute.unary xs 0 with
    | none => field [] []
    | some (i, ys) =>
      match z[i]? with
      | none => field [] []
      | some a => field ys (a :: st)
  | _, _ => field [] []

def advance (z w : Bits) := next z (first w) (rest w)

def finish (w : Bits) : Bool :=
  if first w = [] then
    if (rest w).tail = [] then (rest w).headD false else false
  else false

private theorem field_size (xs st : Bits) : (field xs st).length = 2*xs.length + st.length + 1 := by
  simp [field, unary]; omega

private theorem one_step (z xs st : Bits) (t : ℕ) :
    ∃ ys u, next z xs st = field ys u ∧ (field ys u).length ≤ (field xs st).length ∧
      Compute.evalPostfix z (t+1) xs st = Compute.evalPostfix z t ys u := by
  have reject : Compute.evalPostfix z t [] [] = false := by cases t <;> rfl
  match xs, st with
  | [], st =>
    refine ⟨[], st, rfl, le_rfl, ?_⟩
    rcases st with _|⟨v, _|⟨b, st⟩⟩ <;> cases t <;> rfl
  | false :: op :: xs, a :: b :: st =>
    refine ⟨xs, (if op then a || b else a && b) :: st, rfl, ?_, rfl⟩
    simp only [field_size, List.length_cons]; omega
  | true :: false :: xs, a :: st =>
    refine ⟨xs, (!a) :: st, rfl, ?_, rfl⟩
    simp only [field_size, List.length_cons]; omega
  | true :: true :: xs, st =>
    rw [next, Compute.evalPostfix.eq_4]
    cases h : Compute.unary xs 0 with
    | none => exact ⟨[], [], rfl, by simp [field_size], reject.symm⟩
    | some pair =>
      obtain ⟨i, ys⟩ := pair
      simp only
      cases z[i]? with
      | none => exact ⟨[], [], rfl, by simp [field_size], reject.symm⟩
      | some a =>
        refine ⟨ys, a :: st, rfl, ?_, rfl⟩
        rw [parse_eq] at h
        split at h
        · contradiction
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        have : (UniversalWord.scan xs).length ≤ xs.length := strip_bound _ _
        simp only [field_size, List.length_cons, List.length_tail]; omega
  | [b], st => cases b <;> exact ⟨[], [], rfl, by simp [field_size], reject.symm⟩
  | false :: op :: xs, [] => exact ⟨[], [], rfl, by simp [field_size], reject.symm⟩
  | false :: op :: xs, [a] => exact ⟨[], [], rfl, by simp [field_size], reject.symm⟩
  | true :: false :: xs, [] => exact ⟨[], [], rfl, by simp [field_size], reject.symm⟩

/-- Every iteration preserves or decreases the encoded length. The second
conclusion includes exact fuel exhaustion on incomplete expressions. -/
theorem simulation (z xs st : Bits) (t : ℕ) :
    ((advance z)^[t] (field xs st)).length ≤ (field xs st).length ∧
    finish ((advance z)^[t] (field xs st)) = Compute.evalPostfix z t xs st := by
  induction t generalizing xs st with
  | zero =>
    refine ⟨le_rfl, ?_⟩
    simp only [Function.iterate_zero_apply, finish, first_field, rest_field]
    rcases xs with _|⟨a, xs⟩
    · rcases st with _|⟨b, _|⟨c, st⟩⟩ <;> rfl
    · simp [Compute.evalPostfix]
  | succ t ih =>
    obtain ⟨ys, u, e, h, ok⟩ := one_step z xs st t
    rw [Function.iterate_succ_apply, advance, first_field, rest_field, e, ok]
    exact ⟨(ih ys u).1.trans h, (ih ys u).2⟩

#print axioms simulation
end Adjacent.StackCode.SatWord
