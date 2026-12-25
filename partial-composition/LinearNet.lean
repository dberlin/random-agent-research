module
public import LinearCircuit

@[expose] public section
namespace PartialComposition.Secret.Linear

/-- Layer names are arbitrary types, but each layer supplies its own numbering. -/
inductive Net : Type → Type 1
  | ports {I : Type} (port : Bool → I) : Net I
  | layer {I J : Type} {m : ℕ} (conj : Bool) (number : Fin m ≃ J)
      (edge : J → I → Bool) (rest : Net J) : Net I

variable {I J : Type} {n m w : ℕ}

noncomputable def Net.eval {I : Type} : Net I → Cube I → Bool → Prop
  | .ports port, x, b => x (port b) = true
  | .layer conj _ edge rest, x, b =>
    rest.eval (if conj then allGate (fun j i => edge j i = true) x
               else anyGate (fun j i => edge j i = true) x) b

def Net.depth {I : Type} : Net I → ℕ
  | .ports _ => 0
  | .layer _ _ _ rest => rest.depth + 1

def Net.width {I : Type} : Net I → ℕ
  | .ports _ => 0
  | @Net.layer _ _ m _ _ _ rest => max m rest.width

theorem Net.circuit (c : Net I) (h : c.width ≤ w) : Circuit w c.depth c.eval := by
  induction c with
  | ports port => exact Circuit.ports port
  | @layer I J m conj number edge rest ih =>
    let _ := Fintype.ofEquiv (Fin m) number
    obtain ⟨hm, hr⟩ := max_le_iff.mp (show max m rest.width ≤ w from h)
    have size : Fintype.card J ≤ w := by
      rw [← Fintype.card_congr number, Fintype.card_fin]
      exact hm
    cases conj
    · exact Circuit.disj (fun j i => edge j i = true) size (ih hr)
    · exact Circuit.conj (fun j i => edge j i = true) size (ih hr)

/-- Pure numeric code. Each row is a gate; each column is a previous wire.
    The two output indices are in false, true order. -/
inductive Dense : ℕ → Type
  | ports {n : ℕ} (lo hi : Fin n) : Dense n
  | layer {n m : ℕ} (conj : Bool) (matrix : Vector (Vector Bool n) m)
      (rest : Dense m) : Dense n

def Net.emit {I : Type} {n : ℕ} (c : Net I) (input : Fin n ≃ I) : Dense n :=
  match c with
  | .ports port => .ports (input.symm (port false)) (input.symm (port true))
  | .layer conj number edge rest =>
    .layer conj (Vector.ofFn fun j => Vector.ofFn fun i => edge (number j) (input i))
      (rest.emit number)

/-- Materialize new wire values once, before evaluating the next layer. -/
def Dense.step (conj : Bool) (matrix : Vector (Vector Bool n) m)
    (x : Cube (Fin n)) : Vector Bool m :=
  Vector.ofFn fun j : Fin m =>
    let row := matrix[j.val]
    if conj then decide (∀ i : Fin n, row[i.val] = true → x i = true)
    else decide (∃ i : Fin n, row[i.val] = true ∧ x i = true)

def Dense.values (gates : Vector Bool m) : Cube (Fin m) := fun j => gates[j.val]

/-- Compute both output ports together. Only vector lookup is delayed. -/
def Dense.run {n : ℕ} : Dense n → Cube (Fin n) → Bool × Bool
  | .ports lo hi, x => (x lo, x hi)
  | .layer conj matrix rest, x => rest.run (values (step conj matrix x))

def Dense.eval (c : Dense n) (x : Cube (Fin n)) (b : Bool) : Bool :=
  let out := c.run x
  if b then out.2 else out.1

/-- Number of stored Booleans in all matrices, including absent edges.
    Layer tags, dimensions and output indices are not matrix entries. -/
def Dense.entries {n : ℕ} : Dense n → ℕ
  | .ports _ _ => 0
  | .layer _ matrix rest => matrix.size * n + rest.entries

def Dense.depth {n : ℕ} : Dense n → ℕ
  | .ports _ _ => 0
  | .layer _ _ rest => rest.depth + 1

def Dense.width {n : ℕ} : Dense n → ℕ
  | .ports _ _ => 0
  | .layer _ matrix rest => max matrix.size rest.width

theorem Net.shape_emit (c : Net I) (input : Fin n ≃ I) :
    (c.emit input).depth = c.depth ∧ (c.emit input).width = c.width := by
  induction c generalizing n with
  | ports port => exact ⟨rfl,rfl⟩
  | layer conj number edge rest ih =>
    obtain ⟨d,w⟩ := ih number
    simp only [emit, Dense.depth, Dense.width, Vector.size, depth, width, d, w, and_self]

private theorem step_emit (conj : Bool) (input : Fin n ≃ I) (number : Fin m ≃ J)
    (edge : J → I → Bool) (x : Cube I) :
    Dense.values (Dense.step conj (Vector.ofFn fun j => Vector.ofFn fun i => edge (number j) (input i))
      (x ∘ input)) =
    (if conj then allGate (fun j i => edge j i = true) x
     else anyGate (fun j i => edge j i = true) x) ∘ number := by
  funext j
  apply Bool.eq_iff_iff.mpr
  cases conj <;> simp only [Dense.values, Dense.step, Vector.getElem_ofFn, Fin.eta, Function.comp_apply,
    Bool.false_eq_true, ↓reduceIte, anyGate, allGate, decide_eq_true_eq]
  · exact input.exists_congr (fun _ => Iff.rfl)
  · exact input.forall_congr (fun _ => Iff.rfl)

theorem Net.eval_emit (c : Net I) (input : Fin n ≃ I) (x : Cube I) (b : Bool) :
    (c.emit input).eval (x ∘ input) b = true ↔ c.eval x b := by
  induction c generalizing n with
  | ports port => cases b <;> simp [emit, Dense.eval, Dense.run, eval]
  | layer conj number edge rest ih =>
    simp only [emit, Dense.eval, Dense.run, step_emit, eval]
    exact ih number _

theorem Net.eval_emit_eq (c : Net I) (input : Fin n ≃ I) (x : Cube (Fin n)) :
    (fun b => (c.emit input).eval x b = true) = c.eval (x ∘ input.symm) := by
  funext b
  exact propext (by simpa [Function.comp_def] using c.eval_emit input (x ∘ input.symm) b)

theorem Net.entries_emit_le (c : Net I) (input : Fin n ≃ I) (hn : n ≤ w)
    (h : c.width ≤ w) : (c.emit input).entries ≤ c.depth * w^2 := by
  induction c generalizing n with
  | ports port => simp [emit, Dense.entries, depth]
  | @layer I J m conj number edge rest ih =>
    obtain ⟨hm, hr⟩ := max_le_iff.mp (show max m rest.width ≤ w from h)
    rw [emit, Dense.entries, depth, Nat.add_mul, one_mul, add_comm _ (w^2)]
    exact Nat.add_le_add (by rw [sq]; exact Nat.mul_le_mul hm hn) (ih number hm hr)

#check Net.shape_emit
#print axioms Net.shape_emit
#check Net.circuit
#print axioms Net.circuit
#check Net.eval_emit
#print axioms Net.eval_emit
#check Net.eval_emit_eq
#print axioms Net.eval_emit_eq
#check Net.entries_emit_le
#print axioms Net.entries_emit_le
end PartialComposition.Secret.Linear
