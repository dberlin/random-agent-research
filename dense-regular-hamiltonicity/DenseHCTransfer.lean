module

public import DenseHCSplice

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V I : Type} {G F : DGraph V} {p q : Labels V I} {A : ℝ}

/-- Neighbors measured in the true grouping, required only for changed copies. -/
structure Helpers (G : DGraph V) (p q : Labels V I) (A : ℝ) : Prop where
  row : ∀ i, p.row i ≠ q.row i → A ≤ outTo G i (p.Y (q.row i))
  col : ∀ i, p.col i ≠ q.col i → A ≤ inFrom G i (p.X (q.col i))

theorem Helpers.swap (h : Helpers G p q A) : Helpers (transpose G) p.swap q.swap A := by
  constructor
  · exact h.col
  · exact h.row

theorem Helpers.fix (h : Helpers G p q A) (i : V) : Helpers G p (fixRow p q i) A := by
  refine ⟨?_,h.col⟩
  intro j hj
  by_cases e : j = i
  · subst j; exact (hj (ite_eq_left rfl).symm).elim
  · have eq : (fixRow p q i).row j = q.row j := ite_eq_right e
    rw [eq] at hj ⊢
    exact h.row _ hj

variable [Fintype V] [Fintype I]

theorem splice_step (hf : Forest F) (act : Contains G F) (bal : Balanced q F) (wire : Wired q F)
    (many : Helpers G p q A) (room : 2 * arcCount F + changes p q + Fintype.card (I × I) < A)
    (diff : p ≠ q) : ∃ T r, Forest T ∧ Contains G T ∧ Balanced r T ∧ Wired r T ∧
      Helpers G p r A ∧ changes p r + 1 = changes p q ∧ arcCount T ≤ arcCount F + 1 := by
  by_cases row : ∃ i, p.row i ≠ q.row i
  · obtain ⟨i,bad⟩ := row
    obtain ⟨T,ht,sg,b,w,c⟩ := splice_row hf act bal wire bad (room.trans_le (many.row i bad))
    exact ⟨T,_,ht,sg,b,w,many.fix i,fixRow_progress bad,c⟩
  have col : ∃ i, p.col i ≠ q.col i := by
    by_contra hc
    have er : p.row = q.row := funext fun i => Classical.byContradiction fun e => row ⟨i,e⟩
    have ec : p.col = q.col := funext fun i => Classical.byContradiction fun e => hc ⟨i,e⟩
    cases p; cases q; exact diff (by congr)
  obtain ⟨i,bad⟩ := col
  have b' : p.swap.row i ≠ q.swap.row i := bad
  have spare := room.trans_le (many.col i bad)
  rw [← transpose_size F,← changes_swap p q] at spare
  obtain ⟨T,ht,sg,b,w,c⟩ := splice_row hf.transpose act.transpose bal.swap wire.swap b' spare
  refine ⟨transpose T,(fixRow p.swap q.swap i).swap,ht.transpose,sg.transpose,b.swap,w.swap,
    (many.swap.fix i).swap,?_,?_⟩
  · have e := fixRow_progress b'
    rw [changes_swap] at e
    rw [← changes_swap p,show (fixRow p.swap q.swap i).swap.swap = fixRow p.swap q.swap i from rfl]
    exact e
  · rw [transpose_size]; rw [transpose_size] at c; exact c

/-- Greedy changes never reuse a vertex. Both copies of an original singleton
may require repair; the transposed step checks the updated entire forest. -/
theorem splice (hf : Forest F) (act : Contains G F) (bal : Balanced q F) (wire : Wired q F)
    (many : Helpers G p q A) (room : 2 * (arcCount F + changes p q) + Fintype.card (I × I) < A) :
    ∃ T, Forest T ∧ Contains G T ∧ Balanced p T ∧ Wired p T ∧ arcCount T ≤ arcCount F + changes p q := by
  obtain ⟨t,le⟩ := exists_nat_gt (changes p q)
  induction t generalizing q F with
  | zero => rw [Nat.cast_zero] at le; exact (not_lt.mpr (changes_nonneg _ _) le).elim
  | succ t ih =>
    by_cases same : p = q
    · subst q
      exact ⟨F,hf,act,bal,wire,le_add_of_nonneg_right (changes_nonneg _ _)⟩
    obtain ⟨T,r,ht,sg,b,w,help,eq,c⟩ := splice_step hf act bal wire many
      (by linarith [changes_nonneg p q]) same
    rw [Nat.cast_succ] at le
    obtain ⟨U,hu,sub,bu,wu,cost⟩ := ih ht sg b w help (by linarith) (by linarith)
    exact ⟨U,hu,sub,bu,wu,by linarith⟩

/-- Lemma 8. No positive-weight hypothesis is used here; the right side is
again a virtual tour, allowing the scale-specific thinning to start afresh. -/
theorem transfer [Nontrivial V] {K b L : ℕ} (hk : Fintype.card I ≤ K)
    (imb : Imbalance q b) (thinCap : budget K b ≤ L) (hn : L < Fintype.card V)
    (many : Helpers G p q A) (room : 2 * (L + changes p q) + Fintype.card (I × I) < A) :
    Hamiltonian (virtual G q) → Hamiltonian (virtual G p) := by
  intro tour
  obtain ⟨F,cert⟩ := thin hk imb thinCap hn tour
  obtain ⟨T,ht,act,bal,wire,_⟩ := splice cert.forest cert.actual cert.balance cert.wired many
    (by linarith [cert.small])
  exact virtual_of_wires act ht.toPartial bal wire

end DenseHC.Factor
