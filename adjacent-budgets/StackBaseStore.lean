module
public import StackBaseMacros

@[expose] public section
namespace Adjacent.StackCode

/-- A saved word on stack 3 is encoded in reverse order. Its delimiter
separates it from the caller's arbitrary suffix. -/
def saveBit (i : Fin 4) := Code.pop i (.seq (.push 3 true) (.push 3 true))
    (.seq (.push 3 false) (.push 3 true))

def saveRaw (i : Fin 4) := Code.seq (.push 3 false) (.whileSome i (saveBit i))

theorem run_save0 (w b c d : Bits) :
    Run (saveRaw 0) (regs w b c d) (regs [] b c (enc w.reverse ++ d)) (4*w.length+2) := by
  suffices h : ∀ u v : Bits, Run (.whileSome 0 (saveBit 0)) (regs u b c (enc v ++ d))
      (regs [] b c (enc (u.reverse ++ v) ++ d)) (4*u.length+1) by
    rw [show 4*w.length+2 = 1+(4*w.length+1) by omega]
    have e := h w []
    rw [List.append_nil] at e
    exact (Run.push3 false).seq e
  intro u
  induction u with
  | nil => intro v; exact Run.stopSome rfl
  | cons x xs ih =>
    intro v
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+1 = 3+(4*xs.length+1)+1 by omega]
    refine Run.moreSome (by exact List.cons_ne_nil x xs) ?_ (ih (x::v))
    apply Run.pop0; cases x <;> exact Run.seq (Run.push3 _) (Run.push3 true)

theorem run_save2 (w a b d : Bits) :
    Run (saveRaw 2) (regs a b w d) (regs a b [] (enc w.reverse ++ d)) (4*w.length+2) := by
  suffices h : ∀ u v : Bits, Run (.whileSome 2 (saveBit 2)) (regs a b u (enc v ++ d))
      (regs a b [] (enc (u.reverse ++ v) ++ d)) (4*u.length+1) by
    rw [show 4*w.length+2 = 1+(4*w.length+1) by omega]
    have e := h w []
    rw [List.append_nil] at e
    exact (Run.push3 false).seq e
  intro u
  induction u with
  | nil => intro v; exact Run.stopSome rfl
  | cons x xs ih =>
    intro v
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+1 = 3+(4*xs.length+1)+1 by omega]
    refine Run.moreSome (by exact List.cons_ne_nil x xs) ?_ (ih (x::v))
    apply Run.pop2; cases x <;> exact Run.seq (Run.push3 _) (Run.push3 true)

def saveEncoded := Code.seq (.push 3 false) (.repeatPop 1 (saveBit 1))

theorem run_saveEncoded (w a b c d : Bits) :
    Run saveEncoded (regs a (enc w ++ b) c d) (regs a b c (enc w.reverse ++ d))
      (4*w.length+2) := by
  suffices h : ∀ u v : Bits, Run (.repeatPop 1 (saveBit 1)) (regs a (enc u ++ b) c (enc v ++ d))
      (regs a b c (enc (u.reverse ++ v) ++ d)) (4*u.length+1) by
    rw [show 4*w.length+2 = 1+(4*w.length+1) by omega]
    have e := h w []
    rw [List.append_nil] at e
    exact (Run.push3 false).seq e
  intro u
  induction u with
  | nil =>
    intro v
    have e := Run.stopPop (i := 1) (a := saveBit 1) (r := regs a (false::b) c (enc v ++ d)) rfl
    rw [upd1] at e; exact e
  | cons x xs ih =>
    intro v
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+1 = 3+(4*xs.length+1)+1 by omega]
    refine Run.morePop rfl ?_ (ih (x::v))
    rw [upd1]; apply Run.pop1; cases x <;> exact Run.seq (Run.push3 _) (Run.push3 true)

/-- Rebuild the frame and optionally prepend its contents to the raw output. -/
def restoreBit (copy x : Bool) := Code.seq (.push 1 x)
    (.seq (.push 1 true) (if copy then .push 0 x else .skip))

def restoreBody (copy : Bool) := Code.pop 3 (restoreBit copy true) (restoreBit copy false)

def restoreFrame (copy : Bool) := Code.seq (.push 1 false)
    (.seq (.repeatPop 3 (restoreBody copy)) (.push 1 true))

private theorem run_restoreBit (copy x : Bool) (a b c d : Bits) :
    Run (restoreBody copy) (regs a b c (x::d))
      (regs (if copy then x::a else a) (true::x::b) c d) 4 := by
  apply Run.pop
  rw [upd3]
  cases copy <;> cases x
  all_goals first
    | exact (Run.push1 _).seq ((Run.push1 true).seq (Run.skip _))
    | exact (Run.push1 _).seq ((Run.push1 true).seq (Run.push0 _))

private theorem run_restoreLoop (copy : Bool) (w a b c d v : Bits) :
    Run (.repeatPop 3 (restoreBody copy)) (regs a (enc v ++ b) c (enc w ++ d))
      (regs (if copy then w.reverse ++ a else a) (enc (w.reverse ++ v) ++ b) c d)
      (5*w.length+1) := by
  induction w generalizing a v with
  | nil =>
    have e := Run.stopPop (i := 3) (a := restoreBody copy) (r := regs a (enc v ++ b) c (false::d)) rfl
    rw [upd3] at e
    cases copy <;> exact e
  | cons x xs ih =>
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    rw [show 5*(xs.length+1)+1 = 4+(5*xs.length+1)+1 by omega]
    refine Run.morePop (s := regs (if copy then x::a else a) (enc (x::v) ++ b) c
      (enc xs ++ d)) rfl ?_ ?_
    · rw [upd3]; exact run_restoreBit copy x a (enc v ++ b) c (enc xs ++ d)
    · cases copy
      · exact ih a (x::v)
      · exact ih (x::a) (x::v)

theorem run_restoreFrame (copy : Bool) (w : Bits) (r : Frames) (a d : Bits) :
    Run (restoreFrame copy) (regs a (store r) [] (enc w.reverse ++ d))
      (regs (if copy then w ++ a else a) (store (w::r)) [] d) (5*w.length+3) := by
  have h := run_restoreLoop copy w.reverse a (store r) [] d []
  rw [List.reverse_reverse,List.length_reverse,List.append_nil] at h
  rw [show 5*w.length+3 = 1+(5*w.length+1+1) by omega]
  exact (Run.push1 false).seq (h.seq (Run.push1 true))

/-- A missing frame restores the store sentinel immediately; a successful
lookup restores each skipped frame on the return path. -/
def readStep (copy : Bool) (inner : Code) := Code.pop 1
    (.seq saveEncoded (.seq inner (restoreFrame copy))) (.push 1 false)

def readFrame : ℕ → Code
  | 0 => readStep true .skip
  | i+1 => readStep false (readFrame i)

private theorem run_readStep {p : Code} {a : Bits} {t : ℕ} (copy : Bool)
    (w : Bits) (r : Frames) (d : Bits)
    (h : Run p (regs [] (store r) [] (enc w.reverse ++ d))
      (regs a (store r) [] (enc w.reverse ++ d)) t) :
    Run (readStep copy p) (regs [] (store (w::r)) [] d)
      (regs (if copy then w ++ a else a) (store (w::r)) [] d) (9*w.length+6+t) := by
  rw [show 9*w.length+6+t = 4*w.length+2+(t+(5*w.length+3))+1 by omega]
  apply Run.pop1
  exact (run_saveEncoded w [] (store r) [] d).seq (h.seq (run_restoreFrame copy w r a d))

theorem run_readFrame (i : ℕ) (r : Frames) (d : Bits) :
    ∃ t, t + (r[i]?.getD []).length ≤ 6*(store r).length ∧
      Run (readFrame i) (regs [] (store r) [] d) (regs (r[i]?.getD []) (store r) [] d) t := by
  induction i generalizing r d with
  | zero =>
    cases r with
    | nil => exact ⟨2,by decide,Run.pop1 (Run.push1 false)⟩
    | cons w r =>
      have h := run_readStep true w r d (Run.skip _)
      simp only [ite_true,List.append_nil] at h
      refine ⟨_,?_,h⟩
      rw [length_store_cons]; change 9*w.length+6+1+w.length ≤ _; omega
  | succ i ih =>
    cases r with
    | nil =>
      refine ⟨2,?_,?_⟩
      · simp [store]
      · simp only [List.getElem?_nil,Option.getD_none]; apply Run.pop1; exact Run.push1 false
    | cons w r =>
      obtain ⟨t,ht,h⟩ := ih r (enc w.reverse ++ d)
      rw [List.getElem?_cons_succ]
      refine ⟨_,?_,run_readStep false w r d h⟩
      rw [length_store_cons]; omega

#print axioms run_readFrame
end Adjacent.StackCode
