module
public import Machine

@[expose] public section
namespace Adjacent.Printable

abbrev Env := List ℕ
abbrev Num := Env → ℕ
abbrev Text := Env → List Bool

/-- Unary arithmetic on a stack of loop indices. Bounded recursion clips
its accumulator at every step, so its work is polynomial in the environment. -/
inductive Numeric : Num → Prop where
  | const (n : ℕ) : Numeric (fun _ => n)
  | get (i : ℕ) : Numeric (fun r => r[i]?.getD 0)
  | add {a b} : Numeric a → Numeric b → Numeric (fun r => a r + b r)
  | mul {a b} : Numeric a → Numeric b → Numeric (fun r => a r * b r)
  | sub {a b} : Numeric a → Numeric b → Numeric (fun r => a r - b r)
  | branch {a b c} : Numeric a → Numeric b → Numeric c →
      Numeric (fun r => if a r = 0 then b r else c r)
  | sum {b f} : Numeric b → Numeric f →
      Numeric (fun r => ∑ i ∈ Finset.range (b r), f (i :: r))
  | loop {b m a f} : Numeric b → Numeric m → Numeric a → Numeric f →
      Numeric (fun r => (fun x => min (m r) (f (x :: r)))^[b r] (a r))
  | bind {a f} : Numeric a → Numeric f → Numeric (fun r => f (a r :: r))

inductive Prints : Text → Prop where
  | const (w : List Bool) : Prints (fun _ => w)
  | append {a b} : Prints a → Prints b → Prints (fun r => a r ++ b r)
  | branch {a b c} : Numeric a → Prints b → Prints c →
      Prints (fun r => if a r = 0 then b r else c r)
  | emit {b f} : Numeric b → Prints f →
      Prints (fun r => (List.range (b r)).flatMap fun i => f (i :: r))
  | bind {a f} : Numeric a → Prints f → Prints (fun r => f (a r :: r))

end Adjacent.Printable
