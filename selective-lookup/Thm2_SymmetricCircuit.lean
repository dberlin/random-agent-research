module

public import Thm2_SymmetricBinary

set_option autoImplicit false
@[expose] public section
namespace SelectiveLookup.SymmetricTop
open Finset
open scoped Classical
noncomputable section

variable {b B : ℕ}

abbrev size (b B : ℕ) := 2 ^ b + B * b

/-- Even for zero address length or zero addresses, there is a table bit. -/
theorem size_pos (b B : ℕ) : 0 < size b B := by
  unfold size
  positivity

def index (b B : ℕ) : Word b ⊕ (Fin B × Fin b) ≃ Fin (size b B) :=
  Fintype.equivFinOfCardEq (by simp [Word, size])

def inputVar (b B i : ℕ) : Var b B :=
  if h : i < size b B then
    Sum.elim Var.table (fun p => Var.addr p.1 p.2) ((index b B).symm ⟨i,h⟩)
  else .table (fun _ => false)

def bits (x : LookupInput b B) (i : ℕ) := (inputVar b B i).val x

theorem encode_injective : Function.Injective (fun x : LookupInput b B =>
    code (bits x) (size b B)) := by
  intro x y h
  have eq (u : Word b ⊕ (Fin B × Fin b)) :=
    code_eq.mp h (index b B u).val (index b B u).isLt
  apply Prod.ext
  · funext u
    simpa [bits, inputVar, Var.val] using eq (.inl u)
  · funext i j
    simpa [bits, inputVar, Var.val] using eq (.inr (i,j))

def truth (f : LookupInput b B → Bool) (k : ℕ) :=
  f (Function.invFun (fun x : LookupInput b B => code (bits x) (size b B)) k)

def forward (l i : ℕ) : UpperGate :=
  ⟨[.wire l i false], .symmetric (fun k => k == 1)⟩

theorem forward_val (l i : ℕ) (prev : ℕ → ℕ → Bool) :
    (forward l i).val prev = prev l i := by
  unfold forward UpperGate.val
  simp only [Rule.val, count_positions _ (Pin.val prev)]
  cases h : prev l i <;> simp [Pin.val, h]

/-- `t` forwarding layers after the unary bottom conjunctions. -/
def circuit (t : ℕ) (f : LookupInput b B → Bool) : Circuit b B (t + 2) where
  width j := if j = t + 1 then 1 else size b B
  bottom i := ⟨true, [(inputVar b B i, false)]⟩
  upper j i := if j = t + 1 then top t (size b B) (truth f) else forward (j - 1) i

variable (t : ℕ) (f : LookupInput b B → Bool)

theorem wf : (circuit t f).WF := by
  refine ⟨by omega, by simp [circuit], ?_⟩
  intro j hj hd i hi l k neg hp
  by_cases he : j = t + 1
  · subst j
    simp only [circuit, top] at hp
    obtain ⟨a, ha, e⟩ := pins_mem hp
    cases e
    simp [circuit, ha]
  · simp [circuit, he, forward] at hp
    obtain ⟨rfl, rfl, rfl⟩ := hp
    simpa [circuit, show j - 1 ≠ t + 1 by omega, show j - 1 < j by omega] using
      (show k < size b B by simpa [circuit, he] using hi)

theorem groupOrderLe (q : ℕ) : (circuit t f).GroupOrderLe q := by
  intro j _ _ i _
  by_cases h : j = t + 1
  · rw [show (circuit t f).upper j i = top t (size b B) (truth f) by simp [circuit, h]]
    trivial
  · rw [show (circuit t f).upper j i = forward (j - 1) i by simp [circuit, h]]
    trivial

private theorem next_val (x : LookupInput b B) (j i : ℕ) :
    (circuit t f).vals x (j+2) (j+1) i =
      ((circuit t f).upper (j+1) i).val ((circuit t f).vals x (j+1)) := by
  rw [Circuit.vals]
  simp

theorem forwarded (x : LookupInput b B) (j : ℕ) (hj : j ≤ t) :
    (circuit t f).vals x (j+1) j = bits x := by
  funext i
  induction j with
  | zero => simp [Circuit.vals, circuit, BottomGate.val, bits]
  | succ j ih =>
    rw [next_val]
    have hu : (circuit t f).upper (j+1) i = forward j i := by
      simp [circuit, show j ≠ t by omega]
    rw [hu, forward_val, ih (by omega)]

theorem computes : (circuit t f).eval = f := by
  funext x
  have hu : (circuit t f).upper (t+1) 0 = top t (size b B) (truth f) := by simp [circuit]
  change (circuit t f).vals x (t+2) (t+1) 0 = _
  rw [next_val, hu, top_val, forwarded t f x t le_rfl]
  exact congrArg f (Function.leftInverse_invFun encode_injective x)

#print axioms wf
#print axioms groupOrderLe
#print axioms computes
end
end SelectiveLookup.SymmetricTop
