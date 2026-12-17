module
public import UniversalWordCodec
public import FastArithmetic

@[expose] public section
namespace Adjacent.StackCode.UniversalWord
open Machine
noncomputable section

variable {p n t : Frames → ℕ} {x tape : Fn} {z : Frames → State}

/-- Split the instruction into its six finite alternatives before packing.
Only the tape case increments the read head. -/
private def action (z : State) (tape : Bits) (i : Fin 4) (a b op : ℕ) : State :=
  match op with
  | 1 => {z with pc := a, stack := Function.update z.stack i (false :: z.stack i)}
  | 2 => {z with pc := a, stack := Function.update z.stack i (true :: z.stack i)}
  | 3 => {z with pc := if (z.stack i).headD false then a else b,
                 stack := Function.update z.stack i (z.stack i).tail}
  | 4 => {z with pc := if (z.stack i).isEmpty then a else b}
  | 5 => {z with pc := if feed tape z.used then a else b, used := z.used + 1}
  | _ => {z with pc := 0}

private theorem doAction {i : Frames → Fin 4} {a b : Frames → ℕ}
    (hz : Available z) (ht : Fast tape) (hi : NatFn (fun r => (i r).val))
    (ha : NatFn a) (hb : NatFn b) (op : Fin 6) :
    Available (fun r => action (z r) (tape r) (i r) (a r) (b r) op.val) := by
  have hs := hz.load hi
  fin_cases op
  · exact ⟨NatFn.const 0, hz.used, hz.stack⟩
  · exact hz.write hi ha ((Fast.const [false]).append hs)
  · exact hz.write hi ha ((Fast.const [true]).append hs)
  · refine hz.write hi ?_ hs.tail
    apply transfer (hs.bit ha hb)
    intro r; simp only [apply_ite unary]
  · refine ⟨?_, hz.used, hz.stack⟩
    apply transfer (hs.empty ha hb)
    intro r
    change (if (z r).stack (i r) = [] then _ else _) =
      unary (if ((z r).stack (i r)).isEmpty then a r else b r)
    cases (z r).stack (i r) <;> rfl
  · refine ⟨?_, hz.used.add (NatFn.const 1), hz.stack⟩
    apply transfer ((ht.lookup hz.used).bit ha hb)
    intro r
    change (if feed (tape r) (z r).used then _ else _) =
      unary (if feed (tape r) (z r).used then a r else b r)
    split <;> rfl

private theorem action_eq (p : ℕ) (tape : Bits) (z : State) :
    let d := (entry p (z.pc - 1)).unpair
    let i : Fin 4 := ⟨d.1 / 6 % 4, Nat.mod_lt _ (by decide)⟩
    (if z.pc = 0 then pack z else
      pack (action z tape i d.2.unpair.1 d.2.unpair.2 (d.1 % 6))) =
    pack (step p (feed tape) z) := by
  dsimp only
  rw [step, apply_ite pack]
  congr 1

theorem fastStep (hp : NatFn p) (ht : Fast tape) (hz : Available z) :
    Fast (fun r => pack (step (p r) (feed (tape r)) (z r))) := by
  have e := hp.entry (hz.pc.sub (NatFn.const 1))
  have code := e.unpair₁
  have next := e.unpair₂
  let d := fun r => (entry (p r) ((z r).pc - 1)).unpair
  let i : Frames → Fin 4 := fun r => ⟨(d r).1 / 6 % 4, Nat.mod_lt _ (by decide)⟩
  let op : Frames → Fin 6 := fun r => ⟨(d r).1 % 6, Nat.mod_lt _ (by decide)⟩
  have hi : NatFn (fun r => (i r).val) := (code.div (NatFn.const 6)).mod (NatFn.const 4)
  have ho : NatFn (fun r => (op r).val) := code.mod (NatFn.const 6)
  have hm := select (i := op) (f := fun j r => pack (action (z r) (tape r) (i r)
      (d r).2.unpair.1 (d r).2.unpair.2 j.val)) ho
    (fun j => (doAction hz ht hi next.unpair₁ next.unpair₂ j).pack)
  exact transfer (ifEq hz.pc (NatFn.const 0) hz.pack hm)
    (fun r => action_eq (p r) (tape r) (z r))

theorem fastAdvance (hp : NatFn p) (ht : Fast tape) (hx : Fast x) :
    Fast (fun r => advance (p r) (feed (tape r)) (x r)) :=
  fastStep hp ht (availableUnpack hx)

theorem fastExecute (hp : NatFn p) (hn : NatFn n) (hx : Fast x) (ht : Fast tape)
    (hclock : NatFn t) : Available (fun r => execute (p r) (n r) (x r) (feed (tape r)) (t r)) := by
  have startWord := (availableStart hn hx).pack
  have body := fastAdvance hp.weaken ht.weaken (Fast.get 0)
  have hcap := (NatFn.const 16).mul
    ((((hp.add hn).add (NatFn.length hx)).add hclock).add (NatFn.const 1))
  obtain ⟨e, he⟩ := hcap.bound
  have h : Fast (fun r => (advance (p r) (feed (tape r)))^[(unary (t r)).length]
      (pack (start (n r) (x r)))) := Fast.loop hclock startWord body (by
    refine ⟨e, fun r i hi => ?_⟩
    rw [unary, List.length_replicate] at hi
    exact (simulation_bound (p r) (n r) (x r) (feed (tape r)) hi).trans (he r))
  have hw : Fast (fun r => pack (execute (p r) (n r) (x r) (feed (tape r)) (t r))) := by
    apply transfer h
    intro r
    rw [unary, List.length_replicate]
    exact simulation (p r) (n r) (x r) (feed (tape r)) (t r)
  simpa only [unpack_pack] using availableUnpack hw

theorem fastOutput (hp : NatFn p) (hn : NatFn n) (hx : Fast x) (ht : Fast tape)
    (hclock : NatFn t) :
    Fast (fun r => optionWord (output (p r) (n r) (x r) (feed (tape r)) (t r))) := by
  have hz := fastExecute hp hn hx ht hclock
  apply transfer (ifEq hz.pc (NatFn.const 0) (fastSome (hz.stack 0)) (Fast.const []))
  intro r; unfold output; dsimp only; split <;> rfl

#print axioms fastStep
#print axioms fastExecute
#print axioms fastOutput
end
end Adjacent.StackCode.UniversalWord
