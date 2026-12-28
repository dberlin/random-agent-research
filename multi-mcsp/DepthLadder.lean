module

public import TwistedLadder

/-! Theorem 12: pull a bounded-depth adjacency circuit back to switch bits.
The fan-in cap applies separately at every gate. Unfolding shared subcircuits
needs no extra layer; at fixed depth a polynomial cap still gives polynomial size. -/

@[expose] public section
namespace Multi.DepthLadder
open Multi.ParityEdges Multi.TwistedLadder

/-- Semantic gate rules. The same child may be used by different parents.
Leaves at any depth allow early termination of a path. -/
inductive Gate {I X : Type} (a : I → X → Prop) (w : ℕ) : ℕ → (X → Prop) → Prop
  | const {d} (p : Prop) : Gate a w d (fun _ => p)
  | pos {d} (i : I) : Gate a w d (a i)
  | neg {d} (i : I) : Gate a w d (fun x => ¬ a i x)
  | conj {d k} (cap : k ≤ w) {f : Fin k → X → Prop} (children : ∀ j, Gate a w d (f j)) :
      Gate a w (d+1) (fun x => ∀ j, f j x)
  | disj {d k} (cap : k ≤ w) {f : Fin k → X → Prop} (children : ∀ j, Gate a w d (f j)) :
      Gate a w (d+1) (fun x => ∃ j, f j x)

namespace Gate
variable {I J X : Type} {a : I → X → Prop} {b : J → X → Prop} {w d : ℕ} {f : X → Prop}

theorem dual (h : Gate a w d f) : Gate a w d (fun x => ¬ f x) := by
  classical
  induction h with
  | const p => exact .const (¬p)
  | pos i => exact .neg i
  | neg i => simp only [not_not]; exact .pos i
  | conj cap _ ih => simp only [not_forall]; exact .disj cap ih
  | disj cap _ ih => simp only [not_exists]; exact .conj cap ih

theorem substitute (h : Gate a w d f) (leaves : ∀ i n, Gate b w n (a i)) : Gate b w d f := by
  induction h with
  | const p => exact .const p
  | pos i => exact leaves i _
  | neg i => exact (leaves i _).dual
  | conj cap _ ih => exact .conj cap ih
  | disj cap _ ih => exact .disj cap ih

theorem word_eq {m : ℕ} {out : X → (Fin m → Bool)} (cap : m ≤ w)
    (bits : ∀ j, Gate a w d (fun x => out x j = true)) (y : Fin m → Bool) :
    Gate a w (d+1) (fun x => out x = y) := by
  have h (j : Fin m) : Gate a w d (fun x => out x j = y j) := by
    cases y j with
    | true => exact bits j
    | false => simpa only [Bool.not_eq_true] using (bits j).dual
  rw [show (fun x => out x = y) = fun x => ∀ j, out x j = y j by
    funext x; exact propext funext_iff]
  exact .conj cap h
end Gate

def switches (b : ℕ) (i : Fin b) (x : Cube b) := x i = true

def edges (P : Params) (e : Vertex P × Vertex P) (x : Cube P.b) := twistedLadder P x e.1 e.2

private theorem forward (P : Params) (i : Fin P.b) (s t : Bool) (x : Cube P.b) :
    ladderAdj P x (.rung i s) (.rung (nextRung P i) t) ↔ t = xor s (x i) := by
  constructor
  · rintro ⟨j, a, ⟨e, f⟩ | ⟨e, f⟩⟩
    · obtain ⟨rfl, rfl⟩ := Vertex.rung.inj e
      exact (Vertex.rung.inj f).2
    · have h := (Vertex.rung.inj e).1
      have k := (Vertex.rung.inj f).1
      exact (nextRung_ne_prevRung P i (h.trans (by rw [k, prevRung_nextRung]))).elim
  · rintro rfl
    exact ⟨i, s, .inl ⟨rfl, rfl⟩⟩

private theorem rung_gate (P : Params) (w d : ℕ) (i : Fin P.b) (s t : Bool) :
    Gate (switches P.b) w d (fun x => twistedLadder P x (.rung i s) (.rung (nextRung P i) t)) := by
  by_cases h : fixedAdj P (.rung i s) (.rung (nextRung P i) t)
  · simp only [twistedLadder, h, or_true]; exact .const True
  simp only [twistedLadder, h, or_false, forward]
  have eq : (fun x : Cube P.b => t = xor s (x i)) = fun x => x i = xor s t := by
    funext x
    cases s <;> cases t <;> cases x i <;> simp
  rw [eq]
  cases xor s t with
  | true => exact .pos i
  | false => simpa only [switches, Bool.not_eq_true] using
      (Gate.neg (a := switches P.b) (w := w) (d := d) i)

/-- Every ordered adjacency entry is a literal or a constant, including
internal vertices, the two orientations and the missing rung. -/
theorem edge_gate (P : Params) (w : ℕ) (e : Vertex P × Vertex P) (d : ℕ) :
    Gate (switches P.b) w d (edges P e) := by
  obtain ⟨u,v⟩ := e
  change Gate _ _ _ (fun x => twistedLadder P x u v)
  by_cases h : ∃ x, ladderAdj P x u v
  · obtain ⟨x, i, s, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := h
    · exact rung_gate P w d i s _
    · have symm (u v : Vertex P) : (fun x => twistedLadder P x u v) =
          fun x => twistedLadder P x v u := by
        funext y
        exact propext ⟨twistedLadder_symm P y, twistedLadder_symm P y⟩
      rw [symm]
      exact rung_gate P w d i s _
  · simp only [twistedLadder, not_exists.mp h, false_or]
    exact .const _

theorem equality_gate (P : Params) {w d m : ℕ} (out : Cube P.b → Fin m → Bool)
    (cap : m ≤ w) (bits : ∀ j, Gate (edges P) w d (fun x => out x j = true))
    (y : Fin m → Bool) : Gate (switches P.b) w (d+1) (fun x => out x = y) :=
  (Gate.word_eq (out := out) cap bits y).substitute (edge_gate P w)

#print axioms Gate.dual
#print axioms edge_gate
#check equality_gate
#print axioms equality_gate
end Multi.DepthLadder
