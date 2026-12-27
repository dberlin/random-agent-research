module
public import SudanSimulation
public import Mathlib.Data.List.Indexes

@[expose] public section
noncomputable section
namespace Sudan.CP
open Printer

/-- A private address below N is a copied input. The remaining addresses
are gate indices offset by N. The side identifies which private copy is used. -/
def address {N n : ℕ} (l : Lit (Fin N ⊕ Wire N n)) : Lit (Fin N ⊕ ℕ) :=
  (Sum.map id addr l.1,l.2)

def block (N i : ℕ) (r : Record) : CNF (Fin N ⊕ ℕ) :=
  let one (a b : Bool) : Clause (Fin N ⊕ ℕ) :=
    [(.inr r.1,!a),(.inr r.2.1,!b),(.inr (N+i),r.2.2 a b)]
  [one false false,one false true,one true false,one true true]

/-- Output routine operating solely on unary N and the two-stack printer's
output stream. One four-clause block per record; no choice of a DAG or a
solution of a constraint system is required to print the formula. -/
def emit (N out : ℕ) (rows : List Record) (b : Bool) : CNF (Fin N ⊕ ℕ) :=
  [(.inr out,b)] :: ((rows.mapIdx (block N)).flatten ++
    List.ofFn fun i => [(.inl i,b),(.inr i.val,!b)])

variable {N : ℕ}

theorem address_injective {n : ℕ} : Function.Injective (address (N := N) (n := n)) := by
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  cases x <;> cases y <;> simp [address,addr_injective.eq_iff] at h <;> simp [h]

theorem emit_eq (D : Dag N) (b : Bool) :
    emit N (addr D.out) (List.ofFn fun i => (addr (D.lhs i),addr (D.rhs i),D.op i)) b =
      (D.formula.clauses b).map (List.map address) := by
  simp only [emit,Dag.formula,Dag.clauses,Dag.gates,List.map_cons,List.map_nil,
    List.map_append,List.map_flatten,List.map_ofFn]
  congr 3
  · apply List.ext_getElem
    · simp
    · intro i h h'
      simp [Function.comp_def,block,address,Dag.gate,addr]

/-- Constructibility receipt: a single printer generates both clause lists
by the same fixed transducer. The charge includes two passes over the emitted
blocks and bridges; literal addresses fit in N+size. -/
def Generated (G : Printer) (D : Dag N) (budget : ℕ) :=
  ∃ t, t + 2*size D.formula ≤ budget ∧
    let u := G.tick^[t] (G.init N)
    G.step u.state u.a.head? u.b.head? = none ∧
    ∀ b, emit N u.l u.dump.reverse b = (D.formula.clauses b).map (List.map address)

theorem generate {G : Printer} {D : Dag N} {d : ℕ} (w : G.Writes D ((N+1)^d))
    (s : size D.formula ≤ 30*(N+1)^(d+1)) : Generated G D (61*(N+1)^(d+1)) := by
  obtain ⟨t,lt,h,e,f⟩ := w
  refine ⟨t,?_,h,?_⟩
  · have : (N+1)^d ≤ (N+1)^(d+1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    omega
  · intro b
    rw [e,f]; exact emit_eq D b

end Sudan.CP
