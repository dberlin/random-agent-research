module
public import RepairMachine
@[expose] public section
namespace SignedRepair

/-- Polynomial clocks for nondeterministic one-tape machines. -/
def clock (d n : ℕ) := (n+2)^(d+1)

def NP (L : Language) := ∃ s a d : ℕ, ∃ M : Machine s a,
  ∀ n (w : Word n), L n w ↔ M.Accepts w (clock d n)

/-- Syntactic polynomials with nonnegative integer coefficients. -/
inductive Poly : (ℕ → ℕ) → Prop
  | const (c : ℕ) : Poly (fun _ => c)
  | arg : Poly (fun n => n)
  | add {f g} : Poly f → Poly g → Poly (fun n => f n + g n)
  | mul {f g} : Poly f → Poly g → Poly (fun n => f n * g n)
  | pow {f} : Poly f → (k : ℕ) → Poly (fun n => f n ^ k)

namespace Machine
variable {s a n : ℕ} (M : Machine s a)

def threshold (t : ℕ) := t*(t+2)

def indexed {m : ℕ} (g : Graph m) : Graph m :=
  let rows := Vector.ofFn (fun i => Vector.ofFn (g i))
  fun i j => (rows.get i).get j

theorem indexed_eq {m : ℕ} (g : Graph m) : indexed g = g := by
  funext i j; simp [indexed,Vector.get]; rfl

/-- Each ordered pair of vertices requires a constant number of word
    operations: mixed-radix decoding, input and finite transition-table
    lookups, and the local/compatibility tests. Materialize it once. -/
def matrixWork (d m : ℕ) := d + 32 + 256 * m^2

abbrev Items (s a d r n : ℕ) := Graph.Item (vertices s a (clock d n)) (threshold (clock d n)) r

def reduce (d r : ℕ) (w : Word n) : Run (Sparse (Items s a d r n)) :=
  let t := clock d n
  let o := Graph.printRun (indexed (M.matrix w t)) (threshold t) r
  ⟨o.value, matrixWork d (vertices s a t) + o.cost⟩

def widthBound (s a d r n : ℕ) := Graph.size (vertices s a (clock d n)) r

def timeBound (s a d r n : ℕ) := matrixWork d (vertices s a (clock d n)) +
  Graph.work (widthBound s a d r n)

theorem polynomials (s a d r : ℕ) :
    Poly (timeBound s a d r) ∧ Poly (widthBound s a d r) ∧
    Poly (fun n => Graph.slots (widthBound s a d r n) + 1) ∧
    Poly (fun n => Graph.countBudget (widthBound s a d r n)) ∧
    Poly (fun n => Graph.countBudget (widthBound s a d r n) * Graph.slots (widthBound s a d r n)) := by
  have t : Poly (clock d) := ((Poly.arg.add (.const 2)).pow (d+1))
  have v : Poly (fun n => vertices s a (clock d n)) := by
    have p := t.add (.const 1)
    exact (p.mul p).mul (((Poly.const (s+1)).mul (p.mul (.const ((a+3)*(a+3))))).mul (.const (a+3)))
  have w : Poly (widthBound s a d r) := by
    have p := ((Poly.const 2).mul v).add (.const 1)
    exact p.add (p.mul (p.mul (.const (r+1))))
  have sl : Poly (fun n => Graph.slots (widthBound s a d r n)) :=
    (Poly.const 4).mul ((Poly.const 2).add (w.mul (w.mul w)))
  have co : Poly (fun n => Graph.countBudget (widthBound s a d r n)) :=
    ((Poly.const 1000).mul ((w.add (.const 2)).pow 4)).mul
      ((Poly.const 1).add ((w.mul w).add (w.mul (w.mul w))))
  refine ⟨?_,w,sl.add (.const 1),co,co.mul sl⟩
  have pair : Poly (fun n => Graph.pairBudget (widthBound s a d r n)) :=
    ((Poly.const 8).add ((Poly.const 1).add (w.mul ((Poly.const 8).mul (w.add (.const 1)))))).add w
  have tot : Poly (fun n => Graph.totalBudget (widthBound s a d r n)) := by
    have inn := (Poly.const 1).add (w.mul ((Poly.const 1).add pair))
    exact ((Poly.const 4).add ((Poly.const 2).mul w)).add ((Poly.const 1).add (w.mul ((Poly.const 1).add inn)))
  have rows := ((sl.add (.const 1)).pow 2).mul ((Poly.const 16).mul (w.add (.const 2)))
  exact ((Poly.const (d+32)).add ((Poly.const 256).mul (v.pow 2))).add
    (((rows.add (sl.mul ((Poly.const 4).add tot))).add tot).add (.const 32))

theorem reduction (d r : ℕ) (w : Word n) (c : ℝ) (hc : 0 ≤ c) (h1 : c < 1)
    (hr : 12*c < (1-c)*r) :
    (M.reduce d r w).cost ≤ timeBound s a d r n ∧
    ∃ p, HardCase (M.Accepts w (clock d n)) c (widthBound s a d r n) (M.reduce d r w).value p := by
  let t := clock d n
  let k := threshold t
  let g := M.matrix w t
  have ht : 2 ≤ t := (show 2 ≤ n+2 by omega).trans (Nat.le_self_pow (Nat.succ_ne_zero d) _)
  have hk : 2 ≤ k := ht.trans (Nat.le_mul_of_pos_right _ (by omega : 0 < t+2))
  have he : (t+1)*(t+1) = k+1 := by unfold k threshold; ring
  have hn : k ≤ vertices s a t := by
    unfold vertices; rw [he]; exact (Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hit : (M.Accepts w t) = Clique g (k+1) := by
    rw [← he]; exact propext (M.tableau w ht).symm
  unfold reduce; simp only [indexed_eq]
  refine ⟨Nat.add_le_add_left (Graph.runtime g hn r) _, ?_⟩
  rw [hit]
  exact ⟨_,Graph.dichotomy g hk hn hc h1 hr⟩
end Machine

/-- No external CLIQUE-hardness or Cook--Levin hypothesis. For every fixed
    drift factor the padding is fixed before choosing the language. The
    reducing algorithm is uniform in the input, and computes just the
    integer sparse list and denominator, not a truth value or a repair. -/
theorem npHardStrictImprovement (c : ℝ) (hc : 0 ≤ c) (h1 : c < 1) :
    ∃ r : ℕ, ∀ L : Language, NP L → ∃ s a d : ℕ, ∃ M : Machine s a,
      Poly (Machine.timeBound s a d r) ∧ Poly (Machine.widthBound s a d r) ∧
      Poly (fun n => Graph.slots (Machine.widthBound s a d r n) + 1) ∧
      Poly (fun n => Graph.countBudget (Machine.widthBound s a d r n)) ∧
      Poly (fun n => Graph.countBudget (Machine.widthBound s a d r n) *
        Graph.slots (Machine.widthBound s a d r n)) ∧
      ∀ n (w : Word n), (M.reduce d r w).cost ≤ Machine.timeBound s a d r n ∧
        ∃ p, HardCase (L n w) c (Machine.widthBound s a d r n) (M.reduce d r w).value p := by
  obtain ⟨r,hr⟩ := exists_nat_gt (12*c / (1-c))
  have h : 12*c < (1-c)*r := by rw [mul_comm (1-c)]; exact (div_lt_iff₀ (sub_pos.mpr h1)).mp hr
  refine ⟨r,?_⟩
  rintro L ⟨s,a,d,M,hM⟩
  obtain ⟨t,u,v,x,y⟩ := Machine.polynomials s a d r
  refine ⟨s,a,d,M,t,u,v,x,y,fun n w => ?_⟩
  rw [propext (hM n w)]
  exact M.reduction d r w c hc h1 h

#print axioms Machine.tableau
#print axioms npHardStrictImprovement
end SignedRepair
