module
public import StackCode

@[expose] public section
namespace Adjacent.StackCode

section
variable {a b c d : Bits} {p q : Code} {s : Regs} {t : ℕ}

theorem upd0 (a b c d w : Bits) : Function.update (regs a b c d) 0 w = regs w b c d := by
  funext i; fin_cases i <;> rfl

theorem upd1 (a b c d w : Bits) : Function.update (regs a b c d) 1 w = regs a w c d := by
  funext i; fin_cases i <;> rfl

theorem upd2 (a b c d w : Bits) : Function.update (regs a b c d) 2 w = regs a b w d := by
  funext i; fin_cases i <;> rfl

theorem upd3 (a b c d w : Bits) : Function.update (regs a b c d) 3 w = regs a b c w := by
  funext i; fin_cases i <;> rfl

theorem Run.push0 (x : Bool) : Run (.push 0 x) (regs a b c d) (regs (x::a) b c d) 1 := by
  rw [← upd0 a b c d (x::a)]; exact Run.push ..

theorem Run.push1 (x : Bool) : Run (.push 1 x) (regs a b c d) (regs a (x::b) c d) 1 := by
  rw [← upd1 a b c d (x::b)]; exact Run.push ..

theorem Run.push2 (x : Bool) : Run (.push 2 x) (regs a b c d) (regs a b (x::c) d) 1 := by
  rw [← upd2 a b c d (x::c)]; exact Run.push ..

theorem Run.push3 (x : Bool) : Run (.push 3 x) (regs a b c d) (regs a b c (x::d)) 1 := by
  rw [← upd3 a b c d (x::d)]; exact Run.push ..

theorem Run.pop0 (h : Run (if a.headD false then p else q) (regs a.tail b c d) s t) :
    Run (.pop 0 p q) (regs a b c d) s (t+1) := by
  apply Run.pop; rw [upd0]; exact h

theorem Run.pop1 (h : Run (if b.headD false then p else q) (regs a b.tail c d) s t) :
    Run (.pop 1 p q) (regs a b c d) s (t+1) := by
  apply Run.pop; rw [upd1]; exact h

theorem Run.pop2 (h : Run (if c.headD false then p else q) (regs a b c.tail d) s t) :
    Run (.pop 2 p q) (regs a b c d) s (t+1) := by
  apply Run.pop; rw [upd2]; exact h

end

/-- Move a raw output to the scratch stack, reversing it. -/
def reverse02 := Code.whileSome 0 (.pop 0 (.push 2 true) (.push 2 false))

theorem run_reverse02 (w b c d : Bits) :
    Run reverse02 (regs w b c d) (regs [] b (w.reverse ++ c) d) (3*w.length+1) := by
  induction w generalizing c with
  | nil => exact Run.stopSome rfl
  | cons x xs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 3*(xs.length+1)+1 = 2+(3*xs.length+1)+1 by omega]
    refine Run.moreSome (by exact List.cons_ne_nil x xs) ?_ (ih (x::c))
    apply Run.pop0; cases x <;> exact Run.push2 _

/-- Encode while moving back from scratch. The old stack 1 may have any suffix. -/
def encode21 := Code.whileSome 2 (.pop 2 (.seq (.push 1 true) (.push 1 true))
    (.seq (.push 1 false) (.push 1 true)))

theorem run_encode21 (a b w d : Bits) :
    Run encode21 (regs a (false::b) w.reverse d) (regs a (enc w ++ b) [] d) (4*w.length+1) := by
  suffices h : ∀ u v : Bits, Run encode21 (regs a (enc v ++ b) u d)
      (regs a (enc (u.reverse ++ v) ++ b) [] d) (4*u.length+1) by
    simpa [enc] using h w.reverse []
  intro u
  induction u with
  | nil => intro v; exact Run.stopSome rfl
  | cons x xs ih =>
    intro v
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 4*(xs.length+1)+1 = 3+(4*xs.length+1)+1 by omega]
    refine Run.moreSome (by exact List.cons_ne_nil x xs) ?_ (ih (x::v))
    apply Run.pop2; cases x <;> exact Run.seq (Run.push1 _) (Run.push1 true)

def pushFrame := Code.seq reverse02 (.seq (.push 1 false) (.seq encode21 (.push 1 true)))

theorem run_pushFrame (w : Bits) (r : Frames) (d : Bits) :
    Run pushFrame (regs w (store r) [] d) (regs [] (store (w::r)) [] d) (7*w.length+4) := by
  have h := run_reverse02 w (store r) [] d
  rw [List.append_nil] at h
  rw [show 7*w.length+4 = 3*w.length+1+(1+(4*w.length+1+1)) by omega]
  exact h.seq ((Run.push1 false).seq ((run_encode21 [] (store r) w d).seq (Run.push1 true)))

def dropWord := Code.repeatPop 1 (.pop 1 .skip .skip)

theorem run_dropWord (w a b c d : Bits) :
    Run dropWord (regs a (enc w ++ b) c d) (regs a b c d) (3*w.length+1) := by
  induction w with
  | nil =>
    have h : Run dropWord (regs a (false::b) c d)
        (Function.update (regs a (false::b) c d) 1 b) 1 := Run.stopPop rfl
    rw [upd1] at h; exact h
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1 = 2+(3*xs.length+1)+1 by omega]
    refine Run.morePop rfl ?_ ih
    rw [upd1]; apply Run.pop1; cases x <;> exact Run.skip _

def popFrame := Code.pop 1 dropWord .skip

theorem run_popFrame (w : Bits) (r : Frames) (a d : Bits) :
    Run popFrame (regs a (store (w::r)) [] d) (regs a (store r) [] d) (3*w.length+2) := by
  apply Run.pop1; exact run_dropWord w a (store r) [] d

def count03 := Code.whileSome 0 (.pop 0 (.push 3 true) (.push 3 true))

theorem run_count03 (w b c d : Bits) :
    Run count03 (regs w b c d) (regs [] b c (unary w.length ++ d)) (3*w.length+1) := by
  induction w generalizing d with
  | nil => exact Run.stopSome rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1 = 2+(3*xs.length+1)+1 by omega]
    unfold unary
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    refine Run.moreSome (by exact List.cons_ne_nil x xs) ?_ (ih (true::d))
    apply Run.pop0; cases x <;> exact Run.push3 true

def counter := Code.seq (.push 3 false) count03

theorem run_counter (w b d : Bits) :
    Run counter (regs w b [] d) (regs [] b [] (unary w.length ++ false::d)) (3*w.length+2) := by
  rw [show 3*w.length+2 = 1+(3*w.length+1) by omega]
  exact (Run.push3 false).seq (run_count03 w b [] (false::d))

#print axioms run_pushFrame
#print axioms run_popFrame
#print axioms run_counter
end Adjacent.StackCode
