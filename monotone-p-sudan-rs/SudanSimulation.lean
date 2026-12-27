module
public import SudanRAM
public import SudanCNF
public import SudanRate

@[expose] public section
noncomputable section
open Finset
namespace Sudan.CP

/-- Two stacks, a finite controller and write-only unary output counters.
A flush emits a pair of wire numbers and one truth table and resets both
counters. The unflushed first counter at halt names the output wire. -/
inductive StackOp
  | skip | pop | push (b : Bool)

def StackOp.run : StackOp → List Bool → List Bool
  | .skip, l => l
  | .pop, l => l.tail
  | .push b, l => b::l

abbrev Truth := Bool → Bool → Bool
abbrev Record := ℕ × ℕ × Truth
inductive Emit
  | none | left | right | flush (op : Truth)

structure Printer where
  states : ℕ
  beginState : Fin states
  step : Fin states → Option Bool → Option Bool → Option (Fin states × StackOp × StackOp × Emit)

structure Tape (G : Printer) where
  state : Fin G.states
  a : List Bool
  b : List Bool
  l : ℕ
  r : ℕ
  dump : List Record

namespace Printer
variable (G : Printer)

def init (N : ℕ) : Tape G := ⟨G.beginState,List.replicate N true,[],0,0,[]⟩

def tick (t : Tape G) : Tape G :=
  match G.step t.state t.a.head? t.b.head? with
  | none => t
  | some (i,p,q,e) =>
    let u := { t with state := i, a := p.run t.a, b := q.run t.b }
    match e with
    | .none => u
    | .left => {u with l := t.l+1}
    | .right => {u with r := t.r+1}
    | .flush φ => {u with l := 0, r := 0, dump := (t.l,t.r,φ)::t.dump}

def addr {N n : ℕ} : Wire N n → ℕ := Sum.elim Fin.val (fun j => N+j.val)

theorem addr_injective {N n : ℕ} : Function.Injective (addr (N := N) (n := n)) := by
  rintro (i|i) (j|j) e <;> simp [addr] at * <;> omega

def Writes {N : ℕ} (D : Dag N) (budget : ℕ) :=
  ∃ t ≤ budget, let u := G.tick^[t] (G.init N)
               G.step u.state u.a.head? u.b.head? = none ∧ u.l = addr D.out ∧
               u.dump.reverse = List.ofFn (fun i => (addr (D.lhs i),addr (D.rhs i),D.op i))
end Printer

/-- Uniform deterministic time-to-circuit simulation (Cook's tableau
unrolling; see Arora–Barak, *Computational Complexity*, Ch. 6, uniform
circuits). Stated for the fixed first-order RAM syntax above: integer
expressions are finite, setup enumerates binary polynomials, matrix and
series operators expand to the explicit row and DFS recursions. Only
series calls have data-dependent tree size, certified by `Program.Safe`.
This hypothesis contains no target language or lower-bound parameter. -/
def UniformSimulation : Prop := ∀ p : RAM.Program, ∀ k : ℕ,
    (∀ N, ∀ h : 4 ≤ N, ∀ x, p.Safe h x ((N+1)^k)) →
    ∃ G : Printer, ∃ d : ℕ, ∀ N, ∀ h : 4 ≤ N,
      ∃ D : Dag N, G.Writes D ((N+1)^d) ∧ D.size ≤ (N+1)^d ∧
        D.Computes (fun x => p.run h x = true)

/-- Pudlák (1997), JSL 62, Theorem 5, for the monotone split (the positive
and negative sign restrictions are fields of Split). Size counts internal
fan-in-two gates and length counts all lines including cited axioms. -/
def Pudlak : Prop := ∃ c : ℕ, 1 ≤ c ∧ ∀ {N : ℕ} {A : Type} [Fintype A] [DecidableEq A]
    (D : Split N A), Unsat D → ∀ L, Refutes D L →
      ∃ n ≤ c*L, ∃ f : Signal (Fin N), Circuit n f ∧ ∃ τ : ℝ,
        (∀ x, Side D true x → τ ≤ f x) ∧ (∀ x, Side D false x → f x < τ)

/-- No size advice: the same finite controller produces all DAGs. -/
theorem uniform (sim : UniformSimulation) (C : ℕ) :
    ∃ G : Printer, ∃ d : ℕ, ∀ N, 4 ≤ N →
      ∃ D : Dag N, G.Writes D ((N+1)^d) ∧ D.size ≤ (N+1)^d ∧ D.Computes (fGS C) := by
  have safe : ∀ N, ∀ h : 4 ≤ N, ∀ x, (RAM.code C).Safe h x ((N+1)^2) := by
    intro N h x
    have mono : ∀ b a, b ≤ a → ∀ p : RAM.Program, p.Safe h x b → p.Safe h x a := by
      intro b a le p
      induction p with
      | halt => exact id
      | lt i j _ _ t f => rw [RAM.Program.Safe,RAM.Program.Safe]; split <;> assumption
      | some l t =>
        rw [RAM.Program.Safe,RAM.Program.Safe]
        induction l with
        | single => exact id
        | join _ _ l r => exact fun ⟨hl,hr⟩ => ⟨l hl,r hr⟩
        | series f d =>
          rintro ⟨n,c,m,y⟩
          exact ⟨n.trans le,c.trans le,fun i T hi ht =>
            ⟨(m i T hi ht).1.trans le,fun j => ((m i T hi ht).2 j).trans le⟩,
            fun _ hy => (y _ hy).trans le⟩
    exact mono _ _ (by nlinarith : 2*(N+1) ≤ (N+1)^2) _ (RAM.bounded h x C)
  obtain ⟨G,d,o⟩ := sim (RAM.code C) 2 safe
  refine ⟨G,d,?_⟩
  intro N h
  obtain ⟨D,t,s,r⟩ := o N h
  have e : (fun x => (RAM.code C).run h x = true) = fGS C := by
    funext x; rw [RAM.semantics]; exact propext (Machine.deterministicP C N x).1
  rw [e] at r
  exact ⟨D,t,s,r⟩

/-- Printing the two copies from the generated DAG takes four clauses per
record per side, one bridge per input per side and two unit clauses. -/
theorem size_bound {N d : ℕ} {D : Dag N} (s : D.size ≤ (N+1)^d) :
    size D.formula ≤ 30*(N+1)^(d+1) := by
  rw [Dag.size_eq,pow_succ]
  have p : 1 ≤ (N+1)^d := Nat.one_le_pow _ _ (by omega)
  nlinarith

theorem transfer {C N c L : ℕ} (rob : RobustSunflower C) (h : Large C N) (D : Dag N)
    (d : D.Computes (fGS C))
    (p : ∀ L, Refutes D.formula L → ∃ n ≤ c*L, ∃ f : Signal (Fin N), Circuit n f ∧ ∃ τ : ℝ,
        (∀ x, Side D.formula true x → τ ≤ f x) ∧ (∀ x, Side D.formula false x → f x < τ))
    (ref : Refutes D.formula L) : sizeFloor (width C N) ≤ (c:ℝ)*L := by
  obtain ⟨n,le,f,circ,τ,t,g⟩ := p L ref
  have e : (fGS C (N := N)) = fun x => τ ≤ f x := by
    funext x; apply propext
    have a := D.sides d (monotone C N) x
    exact ⟨fun hx => t _ (a.1.mpr hx),fun hy => by
      by_contra hx; exact (g _ (a.2.mpr hx)).not_ge hy⟩
  exact (worst_case rob h (n := n) ⟨f,circ,τ,e⟩).trans (by exact_mod_cast le)

end Sudan.CP
