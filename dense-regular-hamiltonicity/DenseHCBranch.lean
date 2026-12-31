module

public import DenseHCTransfer
public import DenseHCCalibration

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type} {G : DGraph V} {p q r : Labels V I} {b : ℕ} {A e : ℝ}

structure Allowed (G : DGraph V) (q r : Labels V I) (A : ℝ) : Prop where
  row : ∀ i, A ≤ outTo G i (q.Y (r.row i))
  col : ∀ i, A ≤ inFrom G i (q.X (r.col i))

structure Candidate [Fintype V] (G : DGraph V) (q r : Labels V I) (b : ℕ) (A e : ℝ) : Prop where
  allowed : Allowed G q r A
  near : changes q r ≤ e
  imbal : Imbalance r b

/-- Total semantics of a constrained assignment, including infeasible inputs. -/
def Selects [Fintype V] (G : DGraph V) (q : Labels V I) (b : ℕ) (A e : ℝ) : Option (Labels V I) → Prop
  | none => ∀ r, ¬ Candidate G q r b A e
  | some r => Candidate G q r b A e

def Pass (G : DGraph V) : Option (Labels V I) → Prop
  | none => True
  | some r => Hamiltonian (virtual G r)

theorem pass_of_yes (yes : Hamiltonian G) (o : Option (Labels V I)) : Pass G o := by
  cases o with
  | none => trivial
  | some r => exact (virtual_contains G r).tour yes

theorem changes_symm (p q : Labels V I) : changes p q = changes q p := by
  unfold changes
  rw [errors_symm p.row q.row,errors_symm p.col q.col]

variable [Fintype V]

theorem Allowed.move (h : Allowed G q r A) (p : Labels V I) :
    Allowed G p r (A - changes p q) := by
  constructor
  · intro i
    have le : outTo G i (q.Y (r.row i)) ≤ outTo G i (p.Y (r.row i)) + errors p.col q.col := by
      apply size_union_le
      intro j hj
      by_cases eq : p.col j = q.col j
      · exact Or.inl ⟨eq.trans hj.1,hj.2⟩
      · exact Or.inr eq
    unfold changes
    linarith only [le,h.row i,errors_nonneg p.row q.row]
  · intro i
    have le : inFrom G i (q.X (r.col i)) ≤ inFrom G i (p.X (r.col i)) + errors p.row q.row := by
      apply size_union_le
      intro j hj
      by_cases eq : p.row j = q.row j
      · exact Or.inl ⟨eq.trans hj.1,hj.2⟩
      · exact Or.inr eq
    unfold changes
    linarith only [le,h.col i,errors_nonneg p.col q.col]

theorem Blocks.allowed {R : DGraph V} {c u τ : ℝ} (h : Blocks R p c u τ) (sub : Contains G R)
    (g : I → I) : Allowed G (p.map g) (p.map g) (4 * c * Nat.card V) := by
  constructor
  · intro i
    refine (h.out (p.row i) i rfl).trans (size_mono ?_)
    exact fun j e => ⟨congrArg g e.1,sub _ _ e.2⟩
  · intro i
    refine (h.inn (p.col i) i rfl).trans (size_mono ?_)
    exact fun j e => ⟨congrArg g e.1,sub _ _ e.2⟩

theorem accurate_feasible (truth : Allowed G p p (4 * A)) (imb : Imbalance p b)
    (close : changes p q ≤ e) (error : e ≤ A) : Candidate G q p b (2 * A) e := by
  have avail := truth.move q
  have le : changes q p ≤ e := (changes_symm q p).le.trans close
  have nn : 0 ≤ changes q p := add_nonneg (errors_nonneg q.row p.row) (errors_nonneg q.col p.col)
  exact ⟨⟨fun i => (show 2 * A ≤ 4 * A - changes q p by linarith).trans (avail.row i),
    fun i => (show 2 * A ≤ 4 * A - changes q p by linarith).trans (avail.col i)⟩,le,imb⟩

theorem accurate_pass [Fintype I] [Nontrivial V] {K : ℕ} {o : Option (Labels V I)}
    (truth : Allowed G p p (4 * A)) (imb : Imbalance p b)
    (close : changes p q ≤ e) (error : e ≤ A) (card : Fintype.card I ≤ K)
    (small : budget K b < Fintype.card V)
    (room : 2 * (budget K b + 2 * e) + Fintype.card (I × I) < A)
    (chosen : Selects G q b (2 * A) e o) (pass : Pass G o) : Hamiltonian (virtual G p) := by
  cases o with
  | none => exact (chosen p (accurate_feasible truth imb close error)).elim
  | some r =>
    change Candidate G q r b (2 * A) e at chosen
    have avail := chosen.allowed.move p
    have help : Helpers G p r A := by
      have le : A ≤ 2 * A - changes p q := by linarith
      exact ⟨fun i _ => le.trans (avail.row i),fun i _ => le.trans (avail.col i)⟩
    have dist : changes p r ≤ 2 * e := by linarith [changes_triangle p q r,chosen.near]
    exact transfer card chosen.imbal le_rfl small help (by linarith) pass

end DenseHC.Factor
