module
public import UniversalWordStep

@[expose] public section
namespace Adjacent.StackCode
open Machine
noncomputable section

namespace UniversalWord
variable {p n op s : Frames → ℕ} {x : Fn}

private def merge (s : ℕ) (a b : Option Bits) : Option Bits :=
  match a, b with
  | some data, some body =>
    if 16*(1+data.length)^2 ≤ s then some (compileInput data body) else none
  | _,_ => none

private theorem fastMerge {a b : Frames → Option Bits} (hs : NatFn s)
    (ha : Fast (fun r => optionWord (a r))) (hb : Fast (fun r => optionWord (b r))) :
    Fast (fun r => optionWord (merge (s r) (a r) (b r))) := by
  have hlen := (NatFn.const 1).add (NatFn.length ha.tail)
  have hsize := (NatFn.const 16).mul (hlen.mul hlen)
  have h := ifLe hsize hs (fastSome (fastCompile ha.tail hb.tail)) (Fast.const [])
  apply transfer (ha.empty (Fast.const []) (hb.empty (Fast.const []) h))
  intro r
  cases a r <;> cases b r <;> simp [optionWord, merge, pow_two]
  split
  · rename_i hle; exact ite_eq_left hle
  · rename_i hle; exact ite_eq_right hle

private theorem fastDeterministic (hx : Fast x) (hp : NatFn p) (hn : NatFn n) :
    Fast (fun r => optionWord (dispatch (x r).length (n r) (x r).get 1 (p r))) := by
  have h := hn.sub (NatFn.const 1)
  have hs := NatFn.length hx
  have out := fastOutput hp h.unpair₁ (hx.take h.unpair₂) (Fast.const []) hs
  apply transfer (ifLe h.unpair₂ hs out (Fast.const []))
  intro r
  rw [dispatch]
  split
  · rename_i le
    rw [front_take _ _ le]
    have e : feed [] = fun _ => false := by funext i; simp [feed]
    rw [e]
  · rfl

theorem fastDispatch (hx : Fast x) (hop : NatFn op) (hp : NatFn p) (hn : NatFn n) :
    Fast (fun r => optionWord (dispatch (x r).length (n r) (x r).get (op r) (p r))) := by
  have hs := NatFn.length hx
  have half := hs.div (NatFn.const 2)
  have h0 := fastOutput hp hn (Fast.const []) hx hs
  have h1 := fastDeterministic hx hp hn
  have h2 := fastMerge hs (fastOutput hp hn (Fast.const []) hx half)
    (fastOutput (hop.sub (NatFn.const 2)) hn (Fast.const []) (Fast.const []) half)
  apply transfer (ifEq hop (NatFn.const 0) h0 (ifEq hop (NatFn.const 1) h1 h2))
  intro r
  have e : feed [] = fun _ => false := by funext i; simp [feed]
  rcases op r with _ | _ | v
  · simp [dispatch]
  · rfl
  · simp only [Nat.succ_ne_zero, Nat.succ.injEq, ite_false, e, dispatch, tape_get, merge]
    rfl

def render (s : ℕ) (a : Option Bits) : Bits :=
  match a with
  | none => List.replicate s false
  | some y => if y.length < s then List.ofFn (tag s y) else List.replicate s false

theorem fastRender {a : Frames → Option Bits} (hs : NatFn s)
    (ha : Fast (fun r => optionWord (a r))) : Fast (fun r => render (s r) (a r)) := by
  have hlen := NatFn.length ha.tail
  have hzero := Fast.zeros hs
  have htag := ha.tail.append ((Fast.const [true]).append
    (Fast.zeros ((hs.sub hlen).sub (NatFn.const 1))))
  apply transfer (ha.empty hzero (ifLe hs hlen hzero htag))
  intro r
  cases a r with
  | none => rfl
  | some y =>
    by_cases h : y.length < s r
    · simp [optionWord, render, h, not_le.mpr h, tag_eq _ y h]
    · simp [optionWord, render, h, Nat.le_of_not_lt h]

theorem render_eq (x : Bits) (p n : ℕ) :
    render x.length (dispatch x.length n x.get (p-1).unpair.1 (p-1).unpair.2) =
      List.ofFn (universal x.length p n x.get) := by
  have e : List.replicate x.length false = List.ofFn (fun _ : Fin x.length => false) := by
    apply List.ext_getElem
    · simp
    intro i _ _; simp
  unfold universal
  dsimp only
  cases dispatch x.length n x.get (p-1).unpair.1 (p-1).unpair.2 with
  | none => exact e
  | some y =>
    dsimp only [render]
    split <;> first | rfl | exact e

end UniversalWord

/-- Uniform evaluation, including malformed programs, timeouts, both
half-clock runs, and the final length guard. -/
theorem Fast.universal {x : Fn} {p n : Frames → ℕ}
    (hx : Fast x) (hp : NatFn p) (hn : NatFn n) :
    Fast (fun r => List.ofFn (Machine.universal (x r).length (p r) (n r) (x r).get)) := by
  have h := hp.sub (NatFn.const 1)
  exact UniversalWord.transfer (UniversalWord.fastRender (NatFn.length hx)
    (UniversalWord.fastDispatch hx h.unpair₁ h.unpair₂ hn)) (fun _ => UniversalWord.render_eq ..)

#print axioms Fast.universal
end
end Adjacent.StackCode
