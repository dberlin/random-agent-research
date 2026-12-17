module
public import UniversalWordState
public import HashWordBits

@[expose] public section
namespace Adjacent.StackCode.UniversalWord
open Machine
noncomputable section

variable {a b : Frames → ℕ} {x y : Fn}

theorem transfer (hx : Fast x) (h : ∀ r, x r = y r) : Fast y := funext h ▸ hx

theorem ifLe (ha : NatFn a) (hb : NatFn b) (hx : Fast x) (hy : Fast y) :
    Fast (fun r => if a r ≤ b r then x r else y r) := by
  apply transfer (Fast.empty (ha.sub hb) hx hy)
  intro r; simp [unary, Nat.sub_eq_zero_iff_le]

theorem ifEq (ha : NatFn a) (hb : NatFn b) (hx : Fast x) (hy : Fast y) :
    Fast (fun r => if a r = b r then x r else y r) := by
  apply transfer (ifLe ha hb (ifLe hb ha hx hy) hy)
  intro r; split_ifs <;> first | rfl | omega

/-- Finite data-dependent selection, used for both stack addresses and opcodes. -/
theorem select {n : ℕ} {i : Frames → Fin n} (hi : NatFn (fun r => (i r).val))
    {f : Fin n → Fn} (hf : ∀ j, Fast (f j)) : Fast (fun r => f (i r) r) := by
  have aux (k : ℕ) (hk : k ≤ n) : ∃ w, Fast w ∧ ∀ r, (i r).val < k → w r = f (i r) r := by
    induction k with
    | zero => exact ⟨_, Fast.const [], fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ k ih =>
      obtain ⟨w, hw, he⟩ := ih (by omega)
      refine ⟨_, ifEq hi (NatFn.const k) (hf ⟨k, hk⟩) hw, ?_⟩
      intro r hr
      split
      · rename_i e
        rw [show (⟨k, hk⟩ : Fin n) = i r from Fin.ext e.symm]
      · exact he r (by omega)
  obtain ⟨_, hw, he⟩ := aux n le_rfl
  exact transfer hw (fun r => he r (i r).isLt)

theorem fastField (hx : Fast x) (hy : Fast y) : Fast (fun r => field (x r) (y r)) :=
  hx.size.append ((Fast.const [false]).append (hx.append hy))

theorem fastScan (hx : Fast x) : Fast (fun r => scan (x r)) := by
  obtain ⟨e, he⟩ := hx.bound
  refine Fast.loop hx hx ((Fast.get 0).bit (Fast.get 0).tail (Fast.get 0)) ⟨e, ?_⟩
  exact fun r i _ => (strip_bound i (x r)).trans (he r)

theorem fastFirst (hx : Fast x) : Fast (fun r => first (x r)) :=
  (fastScan hx).tail.take ((NatFn.length hx).sub (NatFn.length (fastScan hx)))

theorem fastRest (hx : Fast x) : Fast (fun r => rest (x r)) :=
  (fastScan hx).tail.drop ((NatFn.length hx).sub (NatFn.length (fastScan hx)))

structure Available (z : Frames → State) : Prop where
  pc : NatFn (fun r => (z r).pc)
  used : NatFn (fun r => (z r).used)
  stack (i : Fin 4) : Fast (fun r => (z r).stack i)

variable {z : Frames → State}

theorem Available.pack (hz : Available z) : Fast (fun r => UniversalWord.pack (z r)) :=
  fastField hz.pc (fastField hz.used (fastField (hz.stack 0)
    (fastField (hz.stack 1) (fastField (hz.stack 2) (hz.stack 3)))))

theorem availableUnpack (hx : Fast x) : Available (fun r => unpack (x r)) := by
  refine ⟨NatFn.length (fastFirst hx), NatFn.length (fastFirst (fastRest hx)), ?_⟩
  have hs := fastRest (fastRest hx)
  intro i; fin_cases i <;> simp [unpack]
  · exact fastFirst hs
  · exact fastFirst (fastRest hs)
  · exact fastFirst (fastRest (fastRest hs))
  · exact fastRest (fastRest (fastRest hs))

theorem availableStart (ha : NatFn a) (hx : Fast x) : Available (fun r => start (a r) (x r)) := by
  refine ⟨NatFn.const 1, NatFn.const 0, ?_⟩
  intro i
  by_cases h : i = 1
  · simp only [start, ite_eq_left h]; exact ha
  by_cases h' : i = 2
  · simp only [start, ite_eq_right h, ite_eq_left h']; exact hx
  simp only [start, ite_eq_right h, ite_eq_right h']; exact Fast.const []

theorem Available.load (hz : Available z) {i : Frames → Fin 4}
    (hi : NatFn (fun r => (i r).val)) : Fast (fun r => (z r).stack (i r)) :=
  select (i := i) (f := fun j r => (z r).stack j) hi hz.stack

theorem Available.write (hz : Available z) {i : Frames → Fin 4}
    (hi : NatFn (fun r => (i r).val)) (ha : NatFn a) (hx : Fast x) :
    Available (fun r => {z r with pc := a r, stack := Function.update (z r).stack (i r) (x r)}) := by
  refine ⟨ha, hz.used, ?_⟩
  intro j
  apply transfer (ifEq (NatFn.const j.val) hi hx (hz.stack j))
  intro r; simp [Function.update_apply, Fin.ext_iff]

/-- Prefix success with a one, reserving the empty word for timeout or failure. -/
def optionWord : Option Bits → Bits
  | none => []
  | some w => true :: w

theorem fastSome (hx : Fast x) : Fast (fun r => optionWord (some (x r))) :=
  (Fast.const [true]).append hx

theorem fastLiteral (ha : NatFn a) {b : Frames → Bool} (hb : Fast (fun r => [b r])) :
    Fast (fun r => literal (a r) (b r)) :=
  (((Fast.const [true,true]).append (Fast.append ha (Fast.const [false]))).append
    (hb.bit (Fast.const []) (Fast.const [true,false]))).append (Fast.const [false,false])

theorem fastConstrain (hx : Fast x) : Fast (fun r => constrain (x r) 0) := by
  have hi := NatFn.length (Fast.get 0)
  apply transfer (hx.emit (fastLiteral hi (hx.weaken.lookup hi)))
  intro r
  rw [constrain_eq]
  simp [feed, unary]

theorem fastCompile (hx : Fast x) (hy : Fast y) : Fast (fun r => compileInput (x r) (y r)) :=
  ((Fast.append ((NatFn.length hx).add (NatFn.length hy)) (Fast.const [false])).append hy).append
    (fastConstrain hx)

#print axioms availableUnpack
#print axioms Available.write
#print axioms fastCompile
end
end Adjacent.StackCode.UniversalWord
