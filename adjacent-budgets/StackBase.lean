module
public import StackBaseStore
public import Runtime

@[expose] public section
namespace Adjacent.StackCode
open Machine (clock PolyLength)
open Adjacent.Runtime (poly_add poly_mul poly_pow poly_const poly_id)

local infixl:65 " ⊕ₚ " => poly_add
local infixl:70 " ⊗ₚ " => poly_mul

private theorem polyTime (e : ℕ) : PolyLength (clock e) := ⟨e,fun _ => le_rfl⟩

private theorem compileBound {p : Code} {f : Fn} {g : ℕ → ℕ} (hg : PolyLength g)
    (h : ∀ (r : Frames) (d : Bits), ∃ t, t + (f r).length ≤ g (store r).length ∧
      Run p (regs [] (store r) [] d) (regs (f r) (store r) [] d) t) : Compiled f := by
  obtain ⟨e,he⟩ := hg
  refine ⟨p,e,fun r d => ?_⟩
  obtain ⟨t,ht,hr⟩ := h r d
  exact ⟨t,ht.trans (he _),hr⟩

private def literal : Bits → Code
  | [] => .skip
  | x::xs => .seq (literal xs) (.push 0 x)

private theorem run_literal (w b d : Bits) :
    Run (literal w) (regs [] b [] d) (regs w b [] d) (w.length+1) := by
  induction w with
  | nil => exact Run.skip _
  | cons x xs ih => exact ih.seq (Run.push0 x)

theorem Compiled.const (w : Bits) : Compiled (fun _ => w) := by
  refine compileBound (p := literal w) (poly_const (w.length+1+w.length)) (fun r d => ?_)
  exact ⟨_,le_rfl,run_literal w (store r) d⟩

theorem Compiled.get (i : ℕ) : Compiled (fun r => r[i]?.getD []) :=
  compileBound (p := readFrame i) (poly_const 6 ⊗ₚ poly_id) (run_readFrame i)

theorem Compiled.append {a b : Fn} (ha : Compiled a) (hb : Compiled b) :
    Compiled (fun r => a r ++ b r) := by
  obtain ⟨p,i,hp⟩ := ha
  obtain ⟨q,j,hq⟩ := hb
  refine compileBound (p := .seq p (.seq (saveRaw 0) (.seq q (.seq (restoreFrame true) popFrame))))
    (poly_const 13 ⊗ₚ polyTime i ⊕ₚ polyTime j ⊕ₚ poly_const 7) (fun r d => ?_)
  obtain ⟨u,hu,ru⟩ := hp r d
  obtain ⟨v,hv,rv⟩ := hq r (enc (a r).reverse ++ d)
  refine ⟨_,?_,ru.seq ((run_save0 (a r) (store r) [] d).seq (rv.seq
    ((run_restoreFrame true (a r) r (b r) d).seq (run_popFrame (a r) r (a r ++ b r) d))))⟩
  rw [List.length_append]; omega

theorem Compiled.tail {a : Fn} (ha : Compiled a) : Compiled (fun r => (a r).tail) := by
  obtain ⟨p,i,hp⟩ := ha
  refine compileBound (p := .seq p (.pop 0 .skip .skip)) (polyTime i ⊕ₚ poly_const 2)
    (fun r d => ?_)
  obtain ⟨u,hu,ru⟩ := hp r d
  refine ⟨u+2,?_,ru.seq ?_⟩
  · rw [List.length_tail]; omega
  · apply Run.pop0; simp only [ite_self]; exact Run.skip _

private theorem run_unary30 (n : ℕ) (a b d : Bits) :
    Run (.repeatPop 3 (.push 0 true)) (regs a b [] (unary n ++ false::d))
      (regs (unary n ++ a) b [] d) (2*n+1) := by
  induction n generalizing a with
  | zero =>
    have h := Run.stopPop (i := 3) (a := .push 0 true) (r := regs a b [] (false::d)) rfl
    rw [upd3] at h; exact h
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    have e : unary (n+1) ++ a = unary n ++ true::a := by
      unfold unary; rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [e]
    refine Run.morePop rfl ?_ (ih (true::a))
    rw [upd3]; exact Run.push0 true

theorem Compiled.size {a : Fn} (ha : Compiled a) :
    Compiled (fun r => unary (a r).length) := by
  obtain ⟨p,i,hp⟩ := ha
  refine compileBound (p := .seq p (.seq counter (.repeatPop 3 (.push 0 true))))
    (poly_const 6 ⊗ₚ polyTime i ⊕ₚ poly_const 3) (fun r d => ?_)
  obtain ⟨u,hu,ru⟩ := hp r d
  have hv := run_unary30 (a r).length [] (store r) d
  rw [List.append_nil] at hv
  refine ⟨_,?_,ru.seq ((run_counter (a r) (store r) d).seq hv)⟩
  simp only [unary,List.length_replicate]; omega

private def clearOutput := Code.whileSome 0 (.pop 0 .skip .skip)

private theorem run_clearOutput (w b d : Bits) :
    Run clearOutput (regs w b [] d) (regs [] b [] d) (3*w.length+1) := by
  induction w with
  | nil => exact Run.stopSome rfl
  | cons x xs ih =>
    rw [List.length_cons,show 3*(xs.length+1)+1 = 2+(3*xs.length+1)+1 by omega]
    refine Run.moreSome (by exact List.cons_ne_nil x xs) ?_ ih
    apply Run.pop0; cases x <;> exact Run.skip _

private def testOutput (empty : Bool) (w : Bits) : Bool :=
  if empty then w.isEmpty else w.headD false

private def chooseCode (empty : Bool) (p q : Code) :=
  (if empty then Code.empty else Code.pop) 0 (.seq clearOutput p) (.seq clearOutput q)

private theorem run_chooseCode {p q : Code} {t : ℕ} {s : Regs} (empty : Bool) (w b d : Bits)
    (h : Run (if testOutput empty w then p else q) (regs [] b [] d) s t) :
    ∃ u, u ≤ 3*w.length+2+t ∧ Run (chooseCode empty p q) (regs w b [] d) s u := by
  cases empty
  · refine ⟨3*w.tail.length+1+t+1,by rw [List.length_tail]; omega,?_⟩
    apply Run.pop0
    change Run (if w.headD false then p else q) _ _ _ at h
    split_ifs at h ⊢ <;> exact (run_clearOutput w.tail b d).seq h
  · refine ⟨3*w.length+1+t+1,by omega,?_⟩
    apply Run.empty
    change Run (if w.isEmpty then _ else _) _ _ _
    change Run (if w.isEmpty then p else q) _ _ _ at h
    split_ifs at h ⊢ <;> exact (run_clearOutput w b d).seq h

private theorem compileChoice {a b c : Fn} (empty : Bool)
    (ha : Compiled a) (hb : Compiled b) (hc : Compiled c) :
    Compiled (fun r => if testOutput empty (a r) then b r else c r) := by
  obtain ⟨p,i,hp⟩ := ha
  obtain ⟨q,j,hq⟩ := hb
  obtain ⟨s,k,hs⟩ := hc
  refine compileBound (p := .seq p (chooseCode empty q s))
    (poly_const 3 ⊗ₚ polyTime i ⊕ₚ poly_const 2 ⊕ₚ polyTime j ⊕ₚ polyTime k) (fun r d => ?_)
  obtain ⟨u,hu,ru⟩ := hp r d
  have select : ∃ t, t + (if testOutput empty (a r) then b r else c r).length ≤
      clock j (store r).length + clock k (store r).length ∧
      Run (if testOutput empty (a r) then q else s) (regs [] (store r) [] d)
        (regs (if testOutput empty (a r) then b r else c r) (store r) [] d) t := by
    split
    · obtain ⟨v,hv,rv⟩ := hq r d; exact ⟨v,by omega,rv⟩
    · obtain ⟨v,hv,rv⟩ := hs r d; exact ⟨v,by omega,rv⟩
  obtain ⟨t,ht,rt⟩ := select
  obtain ⟨v,hv,rv⟩ := run_chooseCode empty (a r) (store r) d rt
  exact ⟨_,by omega,ru.seq rv⟩

theorem Compiled.empty {a b c : Fn} (ha : Compiled a) (hb : Compiled b) (hc : Compiled c) :
    Compiled (fun r => if a r = [] then b r else c r) := by
  simpa only [testOutput,ite_true,List.isEmpty_iff] using compileChoice true ha hb hc

theorem Compiled.bit {a b c : Fn} (ha : Compiled a) (hb : Compiled b) (hc : Compiled c) :
    Compiled (fun r => if (a r).headD false then b r else c r) :=
  compileChoice false ha hb hc

theorem Compiled.bind {a f : Fn} (ha : Compiled a) (hf : Compiled f) :
    Compiled (fun r => f (a r :: r)) := by
  obtain ⟨p,i,hp⟩ := ha
  obtain ⟨q,j,hq⟩ := hf
  refine compileBound (p := .seq p (.seq pushFrame (.seq q popFrame)))
    (poly_const 10 ⊗ₚ polyTime i ⊕ₚ poly_const 6 ⊕ₚ
      poly_pow j (poly_const 2 ⊗ₚ polyTime i ⊕ₚ poly_const 4 ⊕ₚ poly_id)) (fun r d => ?_)
  obtain ⟨u,hu,ru⟩ := hp r d
  obtain ⟨v,hv,rv⟩ := hq (a r :: r) d
  have e : clock j (store (a r::r)).length ≤ (2*clock i (store r).length+4+(store r).length)^j :=
    Nat.pow_le_pow_left (by rw [length_store_cons]; omega) j
  refine ⟨_,?_,ru.seq ((run_pushFrame (a r) r d).seq
    (rv.seq (run_popFrame (a r) r (f (a r::r)) d)))⟩
  omega

private theorem run_unary10 (n : ℕ) (a x : Bits) :
    Run (.repeatPop 1 (.push 0 true)) (regs a (unary n) x [])
      (regs (unary n ++ a) [] x []) (2*n+1) := by
  induction n generalizing a with
  | zero =>
    have h := Run.stopPop (i := 1) (a := .push 0 true) (r := regs a [] x []) rfl
    rw [upd1] at h; exact h
  | succ n ih =>
    rw [show 2*(n+1)+1 = 1+(2*n+1)+1 by omega]
    have e : unary (n+1) ++ a = unary n ++ true::a := by
      unfold unary; rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    rw [e]
    refine Run.morePop rfl ?_ (ih (true::a))
    rw [upd1]; exact Run.push0 true

/-- Move the parameter to output, encode the input beneath it, and push the
parameter last. The result has both scratch stacks free for the program. -/
theorem initialization : ∃ p e, ∀ (n : ℕ) (x : Bits), ∃ t, t ≤ clock e (n+x.length) ∧
    Run p (Machine.start n x).stack (regs [] (store [unary n,x]) [] []) t := by
  obtain ⟨e,he⟩ := poly_const 9 ⊗ₚ poly_id ⊕ₚ poly_const 11
  refine ⟨.seq (.repeatPop 1 (.push 0 true)) (.seq (.push 1 false)
    (.seq (saveRaw 2) (.seq (restoreFrame false) pushFrame))),e,fun n x => ?_⟩
  have start : (Machine.start n x).stack = regs [] (unary n) x [] := by
    funext i; fin_cases i <;> rfl
  rw [start]
  have h := run_unary10 n [] x
  rw [List.append_nil] at h
  refine ⟨_,?_,h.seq ((Run.push1 false).seq ((run_save2 x (unary n) (store []) []).seq
    ((run_restoreFrame false x [] (unary n) []).seq (run_pushFrame (unary n) [x] []))))⟩
  apply le_trans _ (he _)
  simp only [unary,List.length_replicate]; omega

#print axioms Compiled.const
#print axioms Compiled.get
#print axioms Compiled.append
#print axioms Compiled.tail
#print axioms Compiled.size
#print axioms Compiled.empty
#print axioms Compiled.bit
#print axioms Compiled.bind
#print axioms initialization
end Adjacent.StackCode
