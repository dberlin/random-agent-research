module
public import StackBase
public import StackLoops
public import FastArithmetic
public import MachineCode

@[expose] public section
namespace Adjacent.StackCode
open Machine Adjacent.Runtime

theorem Fast.compile {f} (hf : Fast f) : Compiled f := by
  induction hf with
  | const w => exact Compiled.const w
  | get i => exact Compiled.get i
  | append _ _ a b => exact Compiled.append a b
  | tail _ a => exact Compiled.tail a
  | size _ a => exact Compiled.size a
  | empty _ _ _ a b c => exact Compiled.empty a b c
  | bit _ _ _ a b c => exact Compiled.bit a b c
  | bind _ _ a b => exact Compiled.bind a b
  | emit _ _ a b => exact Compiled.emit a b
  | loop _ _ _ bound b a f => exact Compiled.loop b a f bound

/-- A single program, independent of n, the finite input and the tape.
The first phase encodes the two arguments; both phases are charged. -/
theorem Fast.program {f} (hf : Fast f) : ∃ p e, ∀ n (x : Bits) tape,
    output p n x tape (clock e (n+x.length)) = some (f [unary n,x]) := by
  obtain ⟨startCode,d,setup⟩ := initialization
  obtain ⟨body,k,bodyRun⟩ := hf.compile
  obtain ⟨p,hp⟩ := machine (.seq startCode body)
  have poly : PolyLength (fun m => clock d m + clock k (2*m+5)) :=
    poly_add ⟨d,fun _ => le_rfl⟩ (poly_pow k (poly_add (poly_add
      (poly_mul (poly_const 2) poly_id) (poly_const 5)) (poly_const 2)))
  obtain ⟨e,he⟩ := poly
  refine ⟨p,e,fun n x tape => ?_⟩
  obtain ⟨a,ha,ra⟩ := setup n x
  obtain ⟨b,hb,rb⟩ := bodyRun [unary n,x] []
  have sz : (store [unary n,x]).length = 2*(n+x.length)+5 := by
    simp only [length_store_cons,unary,List.length_replicate]
    rw [show (store []).length = 1 from rfl]; omega
  rw [sz] at hb
  exact stable (hp n x tape _ _ (.seq ra rb))
    ((Nat.add_le_add ha ((Nat.le_add_right ..).trans hb)).trans (he _))

/-- The printed length is read from the unary argument, never from a
nonuniform table or a separately supplied length oracle. -/
theorem NatFn.effective {g : ℕ → ℕ}
    (h : NatFn (fun r => g (r[0]?.getD []).length)) : ComputableLength g := by
  obtain ⟨p,e,hp⟩ := Fast.program h
  refine ⟨p,fun n => ⟨_,_,hp n [] (fun _ => false),?_⟩⟩
  simp [unary]

#print axioms Fast.compile
#print axioms Fast.program
#print axioms NatFn.effective
end Adjacent.StackCode

namespace Adjacent.Printable
open Machine StackCode

theorem Prints.program {f} (h : Prints f) : ∃ p e, ∀ n,
    output p n [] (fun _ => false) (clock e n) = some (f [n]) := by
  have hf := printer h (Registers.nil.cons (NatFn.length (Fast.get 0)))
  obtain ⟨p,e,hp⟩ := hf.program
  exact ⟨p,e,fun n => by simpa [StackCode.unary] using hp n [] (fun _ => false)⟩

#print axioms Prints.program
end Adjacent.Printable
