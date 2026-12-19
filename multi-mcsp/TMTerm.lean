module

public import TMBase

@[expose] public section
namespace Multi.TM
open SignedRepair

def unary (n : ℕ) : Bits := List.replicate n true

@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

theorem unary_succ (n : ℕ) : unary (n+1) = true :: unary n := List.replicate_succ

/-- The loop binds the accumulator, unconsumed suffix and unary index in that order. -/
inductive Term where
  | pick (i : ℕ)
  | nil
  | cons (b : Bool) (t : Term)
  | tail (t : Term)
  | skip (t : Term)
  | cond (test : Term) (b : Option Bool) (yes no : Term)
  | fold (src init body : Term)

def iter (body : Store → Bits × ℕ) (ρ : Store) (src init : Bits) : ℕ → Bits × ℕ
  | 0 => (init,1)
  | i+1 =>
    let (a,t) := iter body ρ src init i
    let (b,u) := body (a :: src.drop i :: unary i :: ρ)
    (b,t+u+1)

def Term.run : Term → Store → Bits × ℕ
  | .pick i, ρ => (ρ[i]?.getD [],1)
  | .nil, _ => ([],1)
  | .cons b t, ρ => let (v,k) := t.run ρ; (b :: v,k+1)
  | .tail t, ρ => let (v,k) := t.run ρ; (v.tail,k+1)
  | .skip t, ρ => let (v,k) := t.run ρ.tail; (v,k+1)
  | .cond t b y n, ρ =>
    let (v,k) := t.run ρ
    let (u,l) := if v.head? = b then y.run ρ else n.run ρ
    (u,k+l+1)
  | .fold s z body, ρ =>
    let (v,k) := s.run ρ
    let (a,l) := z.run ρ
    let (b,t) := iter body.run ρ v a v.length
    (b,k+l+t+1)

variable {X : Type}

def Bound (m f : X → ℕ) : Prop := ∃ p, Poly p ∧ ∀ x, f x ≤ p (m x)

def C (m : X → ℕ) (Γ : X → Store) (f : X → Bits) : Prop :=
  ∃ e : Term, (∀ x, (e.run (Γ x)).1 = f x) ∧ Bound m (fun x => (e.run (Γ x)).2) ∧
    Bound m (fun x => (f x).length)

def U (m : X → ℕ) (Γ : X → Store) (f : X → ℕ) : Prop := C m Γ (fun x => unary (f x))

abbrev StepsOf (s : X → Bits) := Σ x, Fin (s x).length

def frame (Γ : X → Store) (s : X → Bits) (a : X → ℕ → Bits) (y : StepsOf s) : Store :=
  a y.1 y.2 :: (s y.1).drop y.2 :: unary y.2 :: Γ y.1

end Multi.TM
