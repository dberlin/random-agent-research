module
public import SignalBound

@[expose] public section
namespace PartialComposition.Secret.Linear.ParityPrice
open LocalRead Finset
open scoped Classical
noncomputable section
variable {N : ℕ}

/-- A sign character of an m-bit address, ignoring any higher bits. -/
structure Mask (m : ℕ) where
  val : ℕ → ℝ
  zero : val 0 = 1
  add : ∀ x y, val (x ^^^ y) = val x * val y
  trunc : ∀ x, val (x % 2^m) = val x

def unit (m : ℕ) : Mask m := ⟨fun _ => 1,rfl,fun _ _ => (one_mul _).symm,fun _ => rfl⟩

theorem Mask.sq {m : ℕ} (f : Mask m) (x : ℕ) : f.val x * f.val x = 1 := by
  rw [← f.add, Nat.xor_self, f.zero]

abbrev Price (N : ℕ) := Mask (labels N) → ℕ → Prop

def leaf (N : ℕ) : Price N := fun f d => d = 1 ∨ (d = 0 ∧ ∀ x, f.val x = 1)

abbrev Draw (N t : ℕ) (l : List ℕ) := Fin (weight (bits N) l) × Digit N t

def out (v : Valid N) (t : ℕ) (l : List ℕ) (x : ℕ) (d : Draw N t l) (j : Group N) :=
  assemble v t l j x d.1.val d.2.1.val (d.2.2 j).val

def row (v : Valid N) (t : ℕ) (l : List ℕ) (f : Group N → Mask (labels N))
    (x : ℕ) (d : Draw N t l) : ℝ := ∏ j, (f j).val (out v t l x d j)

/-- The same draw supplies every child: in particular, slot and rank are shared. -/
def step (v : Valid N) (t : ℕ) (l : List ℕ) (P : Price N) : Price N := fun g d =>
  ∃ (f : Group N → Mask (labels N)) (c : Group N → ℕ) (s : ℝ),
    (∀ j, P (f j) (c j)) ∧ ∑ j, c j = d ∧ s*s = 1 ∧
    ∀ x a, row v t l f x a = s * g.val x

def sites (N : ℕ) : (l : List ℕ) → Finset (Place N l)
  | [] => {()}
  | _ :: l => (sites N l) ×ˢ univ

def witness (v : Valid N) (l : List ℕ) (P : Price N) (d : ℕ) : Prop :=
  ∃ (f : Place N l → Mask (labels N)) (c : Place N l → ℕ) (s : ℝ),
    (∀ p, P (f p) (c p)) ∧ (∑ p ∈ sites N l, c p) ≤ d ∧ s*s = 1 ∧
    ∀ a : Choices N l, (∏ p ∈ sites N l, (f p).val (keyAt v l a p)) = s * sgn (colorAt N l a)

def solve (v : Valid N) : List ℕ → Price N → ℕ → Prop
  | [], P, d => ∃ (f : Mask (labels N)) (c : ℕ), P f c ∧ c ≤ d ∧ f.val 1 = -1
  | t :: l, P, d => solve v l (step v t l P) d

end
end PartialComposition.Secret.Linear.ParityPrice
