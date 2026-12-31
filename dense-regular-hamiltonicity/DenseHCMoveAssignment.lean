module

public import DenseHCResidualBound
public import DenseHCPacking

@[expose] public section

namespace DenseHC.Factor.Assign
open Finset Profile
open scoped Classical

variable {I V : Type}

/-- Pick a single eligible copy per old label. Even when a label does not move,
the same convention can be used: resetting a label to itself is harmless. -/
def Realizes (M : V → I → Prop) (p f : V → I) (g : I → I) (o : I → Option V) :=
  (∀ i, f i = if o (p i) = some i then g (p i) else p i) ∧
  ∀ a, First (fun i => p i = a ∧ M i (g a)) (o a)

variable {M : V → I → Prop} {p f : V → I} {g : I → I} {o : I → Option V}

theorem Realizes.legal (h : Realizes M p f g o) (legal : ∀ i, M i (p i)) : ∀ i, M i (f i) := by
  intro i
  rw [h.1 i]
  split
  · rename_i e; exact ((h.2 _).1 i e).2
  · exact legal i

variable [Fintype V] [Fintype I]

omit [Fintype V] in
theorem Realizes.error (h : Realizes M p f g o) : errors p f ≤ Fintype.card I := by
  have eq : ∀ i, p i ≠ f i → o (p i) = some i := fun i ne =>
    Classical.byContradiction fun e => ne (by rw [h.1,ite_eq_right e])
  have le : errors p f ≤ size (fun _ : I => True) := by
    apply size_le_inj p (fun _ _ => trivial)
    intro i hi j hj e
    apply Option.some.inj
    exact (eq i hi).symm.trans ((congrArg o e).trans (eq j hj))
  simpa only [size_all,Nat.card_eq_fintype_card] using le

theorem Realizes.count (h : Realizes M p f g o) (valid : Valid M p g) (s : Finset I) :
    size (fun i => f i ∈ s) - size (fun i => p i ∈ s) = shift g s := by
  let D := fun a => ind (g a ∈ s) - ind (a ∈ s)
  let E := fun i a => if o a = some i then D a else 0
  have rows : ∀ i, ind (f i ∈ s) - ind (p i ∈ s) = ∑ a, E i a := by
    intro i
    rw [sum_eq_single (p i)]
    · rw [h.1 i]
      by_cases e : o (p i) = some i <;> simp [E,D,e]
    · intro a _ ha
      exact ite_eq_right fun e => ha ((h.2 a).1 i e).1.symm
    · simp
  have columns : ∀ a, ∑ i, E i a = D a := by
    intro a
    rcases valid a with same|⟨i,e⟩
    · have z : D a = 0 := by simp [D,same]
      simp [E,z]
    obtain ⟨j,he⟩ := (h.2 a).2 i e
    simp [E,he]
  rw [size_sum,size_sum,← sum_sub_distrib]
  simp_rw [rows]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => columns a

variable {m : Menu V I} {q r : Labels V I}

/-- Successful updates lower the total positive defect by exactly one. No
path operation is assumed: a pair of finite maps and the realized copies
specify the simultaneous assignment. -/
structure Iteration (m : Menu V I) (q r : Labels V I) : Prop where
  legal : LegalAssignment m r
  progress : (potential r + 1 = potential q ∧ changes q r ≤ 2 * Fintype.card I) ∨
    (r = q ∧ ∀ t, LegalAssignment m t → potential q ≤ potential t)

theorem step {a : Plan I} {x y : I → Option V} (legal : LegalAssignment m q)
    (ok : Augment m q a) (row : Realizes m.row q.row r.row a.1 x)
    (col : Realizes m.col q.col r.col a.2 y) : Iteration m q r := by
  obtain ⟨i,j,hi,hj,route⟩ := ok
  refine ⟨⟨row.legal legal.1,col.legal legal.2⟩,Or.inl ⟨unit_change hi hj ?_,?_⟩⟩
  · intro s
    unfold excess
    linarith only [row.count route.row s,col.count route.col s,route.change s]
  · unfold changes
    linarith only [row.error,col.error]

theorem stopped (legal : LegalAssignment m q) (no : ¬ ∃ a, Augment m q a) : Iteration m q q :=
  ⟨legal,Or.inr ⟨rfl,fun _ ok => le_of_not_gt fun h => no (augment_of_better ok h)⟩⟩

/-- After n iterations the potential is minimum. The number of changed copies
is bounded by the initial defect, rather than by the worst-case run length. -/
theorem optimize (m : Menu V I) (r : ℕ → Labels V I) (legal : LegalAssignment m (r 0))
    (steps : ∀ t, t < Nat.card V → Iteration m (r t) (r (t+1))) :
    LegalAssignment m (r (Nat.card V)) ∧
      (∀ v, LegalAssignment m v → potential (r (Nat.card V)) ≤ potential v) ∧
      changes (r 0) (r (Nat.card V)) ≤ 2 * Fintype.card I * potential (r 0) := by
  have loop : ∀ t ≤ Nat.card V, LegalAssignment m (r t) ∧
      (∀ v, LegalAssignment m v → potential (r t) ≤ potential v ∨
        potential (r t) + t ≤ potential (r 0)) ∧
      changes (r 0) (r t) + 2 * Fintype.card I * potential (r t) ≤
        2 * Fintype.card I * potential (r 0) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨legal,fun _ _ => Or.inr (by simp),?_⟩
      simp [changes,errors,size_sum,ind]
    | succ t ih =>
      intro ht
      obtain ⟨_,prev,cost⟩ := ih (Nat.le_of_succ_le ht)
      have it := steps t ht
      refine ⟨it.legal,?_⟩
      rcases it.progress with ⟨eq,small⟩|⟨eq,minim⟩
      · constructor
        · intro v ok
          rw [Nat.cast_succ]
          rcases prev v ok with a|a
          · exact Or.inl (by linarith)
          · exact Or.inr (by linarith)
        · rw [← eq,mul_add,mul_one] at cost
          linarith only [cost,small,changes_triangle (r 0) (r t) (r (t+1))]
      · rw [eq]
        exact ⟨fun v ok => Or.inl (minim v ok),cost⟩
  obtain ⟨ok,minim,cost⟩ := loop _ le_rfl
  refine ⟨ok,?_,?_⟩
  · intro v hv
    rcases minim _ hv with h|h
    · exact h
    · linarith only [h,potential_order (r 0),potential_positive v]
  · exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (potential_positive _))).trans cost

end DenseHC.Factor.Assign
