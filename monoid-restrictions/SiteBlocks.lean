module

public import Windows

@[expose] public section
namespace MonoidRestrictions.Physical

variable {I M : Type} [DecidableEq I] (owner : ℕ → I) (active : ℕ → Prop)

/-- Only selected owners with an active read in this child count as hits. -/
def childHit (a D R : ℕ) (S : Finset I) (i : I) (p : ℕ) : Prop :=
  i ∈ S ∧ p < R ∧ ∃ q, a + p*D ≤ q ∧ q < a + (p+1)*D ∧ active q ∧ owner q = i

variable [DecidablePred active] (u : ℕ → Bool → M)

/-- Inactive addresses retain their baseline factors, even for an owner in B. -/
def siteFactor (B : Finset I) (q : ℕ) : M :=
  if active q then u q (decide (owner q ∈ B)) else u q false

variable [Monoid M] (a D R : ℕ)

/-- The ordered product in the p-th child, with a global starting address a. -/
def childValue (B : Finset I) (p : ℕ) : M :=
  piece (siteFactor owner active u) B (a + p*D) (a + (p+1)*D)

theorem piece_childValue (B : Finset I) :
    piece (childValue owner active u a D) B 0 R =
      piece (siteFactor owner active u) B a (a + R*D) := by
  simp only [piece, Nat.sub_zero, Nat.add_sub_cancel_left]
  induction R with
  | zero => simp
  | succ R ih =>
    rw [List.range'_1_concat, Nat.zero_add, List.map_append, List.prod_append,
      List.map_singleton, List.prod_singleton, ih, Nat.succ_mul, ← List.range'_append_1,
      List.map_append, List.prod_append]
    simp [childValue, piece, Nat.succ_mul, ← Nat.add_assoc]

theorem local_childValue (S : Finset I) :
    Local R (childHit owner active a D R S) (fun B => childValue owner active u a D (B ∩ S)) := by
  intro p hp B C agree
  unfold childValue piece
  apply congrArg List.prod
  apply List.map_congr_left
  intro q hq
  obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hq
  by_cases ha : active q
  · simp only [siteFactor, ite_eq_left ha]
    apply congrArg (u q)
    rw [decide_eq_decide, Finset.mem_inter, Finset.mem_inter]
    by_cases hs : owner q ∈ S
    · rw [agree (owner q) ⟨hs,hp,q,lo,by omega,ha,rfl⟩]
    · simp [hs]
  · simp [siteFactor, ha]

end MonoidRestrictions.Physical
