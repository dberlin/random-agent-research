module
public import Machine

@[expose] public section
namespace Adjacent.StackCode

abbrev Bits := List Bool
abbrev Frames := List Bits
abbrev Regs := Fin 4 → Bits

/-- Structured assembly over the four Machine stacks. Pop branches on
headD false and removes the top bit, even on the false branch. -/
inductive Code where
  | skip
  | push (i : Fin 4) (b : Bool)
  | seq (a b : Code)
  | pop (i : Fin 4) (yes no : Code)
  | empty (i : Fin 4) (yes no : Code)
  | repeatPop (i : Fin 4) (body : Code)
  | whileSome (i : Fin 4) (body : Code)

/-- Dynamic instruction charge, including each branch and back edge test.
The last false pop in repeatPop consumes the delimiter. -/
inductive Run : Code → Regs → Regs → ℕ → Prop where
  | skip (r) : Run .skip r r 1
  | push (r : Regs) (i b) : Run (.push i b) r (Function.update r i (b :: r i)) 1
  | seq {a b r s t u v} : Run a r s u → Run b s t v → Run (.seq a b) r t (u+v)
  | pop {i a b} {r : Regs} {s u} : Run (if (r i).headD false then a else b)
      (Function.update r i (r i).tail) s u → Run (.pop i a b) r s (u+1)
  | empty {i a b} {r : Regs} {s u} : Run (if (r i).isEmpty then a else b) r s u →
      Run (.empty i a b) r s (u+1)
  | stopPop {i a} {r : Regs} : (r i).headD false = false →
      Run (.repeatPop i a) r (Function.update r i (r i).tail) 1
  | morePop {i a} {r : Regs} {s t u v} : (r i).headD false = true →
      Run a (Function.update r i (r i).tail) s u → Run (.repeatPop i a) s t v →
      Run (.repeatPop i a) r t (u+v+1)
  | stopSome {i a} {r : Regs} : r i = [] → Run (.whileSome i a) r r 1
  | moreSome {i a} {r : Regs} {s t u v} : r i ≠ [] → Run a r s u → Run (.whileSome i a) s t v →
      Run (.whileSome i a) r t (u+v+1)

def enc : Bits → Bits
  | [] => [false]
  | b :: bs => true :: b :: enc bs

def store : Frames → Bits
  | [] => [false]
  | w :: ws => true :: (enc w ++ store ws)

theorem length_enc (w : Bits) : (enc w).length = 2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons x xs ih => simp only [enc,List.length_cons]; omega

theorem length_store_cons (w : Bits) (r : Frames) :
    (store (w::r)).length = 2*w.length+2+(store r).length := by
  simp only [store,List.length_cons,List.length_append,length_enc]; omega

def regs (a b c d : Bits) : Regs := ![a,b,c,d]

abbrev Fn := Frames → Bits

def Realizes (p : Code) (f : Fn) (e : ℕ) := ∀ (r : Frames) (tail : Bits),
  ∃ t, t + (f r).length ≤ Machine.clock e (store r).length ∧
    Run p (regs [] (store r) [] tail) (regs (f r) (store r) [] tail) t

/-- r is the whole accessible frame stack. Any caller data must be
separated from r, since an out-of-range get returns the empty word. -/
def Compiled (f : Fn) := ∃ p e, Realizes p f e

def unary (n : ℕ) := List.replicate n true

/-- Polynomially bounded word programs. The time of loop iterations is
bounded using the size of every intermediate accumulator, not only the last. -/
inductive Fast : Fn → Prop where
  | const (w : Bits) : Fast (fun _ => w)
  | get (i : ℕ) : Fast (fun r => r[i]?.getD [])
  | append {a b} : Fast a → Fast b → Fast (fun r => a r ++ b r)
  | tail {a} : Fast a → Fast (fun r => (a r).tail)
  | size {a} : Fast a → Fast (fun r => unary (a r).length)
  | empty {a b c} : Fast a → Fast b → Fast c →
      Fast (fun r => if a r = [] then b r else c r)
  | bit {a b c} : Fast a → Fast b → Fast c →
      Fast (fun r => if (a r).headD false then b r else c r)
  | bind {a f} : Fast a → Fast f → Fast (fun r => f (a r :: r))
  | emit {b f} : Fast b → Fast f →
      Fast (fun r => (List.range (b r).length).flatMap fun i => f (unary i :: r))
  | loop {b a f : Fn} : Fast b → Fast a → Fast f →
      (∃ e, ∀ r i, i ≤ (b r).length →
        ((fun x => f (x :: r))^[i] (a r)).length ≤ Machine.clock e (store r).length) →
      Fast (fun r => (fun x => f (x :: r))^[(b r).length] (a r))

end Adjacent.StackCode
