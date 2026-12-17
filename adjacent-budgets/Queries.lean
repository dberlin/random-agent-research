module
public import Selectors
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace Adjacent
open Finset
open scoped Classical
noncomputable section
variable {m p q t g a r : ℕ}

abbrev Batch (q t : ℕ) := Fin q → Word t
abbrev Qs (q t : ℕ) := Fin q → Word t → Prop
abbrev Problems (p q t : ℕ) := (Fin p → Prop) → Qs q t

def Solves (Q : Qs q t) (u : Batch q t) := ∀ i z, Q i z → Q i (u i)

def pack (u v : Batch q t) : Word (q*t+q*t) := fun i =>
  match finSumFinEquiv.symm i with
  | .inl k => u (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  | .inr k => v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

def leftBatch (w : Word (q*t+q*t)) : Batch q t := fun i j =>
  w (finSumFinEquiv (.inl (finProdFinEquiv (i,j))))
def rightBatch (w : Word (q*t+q*t)) : Batch q t := fun i j =>
  w (finSumFinEquiv (.inr (finProdFinEquiv (i,j))))

@[simp] theorem left_pack (u v : Batch q t) : leftBatch (pack u v) = u := by
  funext i j; simp only [pack,leftBatch,Equiv.symm_apply_apply]
@[simp] theorem right_pack (u v : Batch q t) : rightBatch (pack u v) = v := by
  funext i j; simp only [pack,rightBatch,Equiv.symm_apply_apply]

def compareSlots (Q : Qs q t) (u z : Batch q t) := ∀ i, Q i (z i) → Q i (u i)

/-- Two independent challenge halves, even if the verifier is duplicated. -/
def rowTest (A B : Qs q t) : Test (q*t+q*t) := fun w z =>
  compareSlots A (leftBatch w) (leftBatch z) ∧ compareSlots B (rightBatch w) (rightBatch z)

theorem rowTest_iff (A B : Qs q t) (w : Word (q*t+q*t)) :
    (∀ z, rowTest A B w z) ↔ Solves A (leftBatch w) ∧ Solves B (rightBatch w) := by
  constructor
  · intro h
    constructor
    · intro i z hz
      have hh := (h (pack (fun _ => z) (fun _ => z))).1 i
      rw [left_pack] at hh
      exact hh hz
    · intro i z hz
      have hh := (h (pack (fun _ => z) (fun _ => z))).2 i
      rw [right_pack] at hh
      exact hh hz
  · rintro ⟨ha,hb⟩ z
    exact ⟨fun i => ha i _,fun i => hb i _⟩

theorem solves_exists (Q : Qs q t) : ∃ u, Solves Q u := by
  have H : ∀ i, ∃ w, ∀ z, Q i z → Q i w := by
    intro i
    by_cases h : ∃ z, Q i z
    · obtain ⟨z,hz⟩ := h; exact ⟨z,fun _ _ => hz⟩
    exact ⟨fun _ => false,fun z hz => (h ⟨z,hz⟩).elim⟩
  choose u hu using H
  exact ⟨u,hu⟩

variable (S I : Problems p q t)

/-- Left half: search on nonzero rows, inversion on row zero. Right half:
inversion on every row. The predicates are evaluated on the same payload. -/
def questions (m : ℕ) : Family p m (q*t+q*t) := fun data j =>
  rowTest (if j = 0 then I data else S data) (I data)

theorem questions_total (data : Fin p → Prop) (j : Fin (m+1)) :
    ∃ w, ∀ z, questions S I m data j w z := by
  obtain ⟨u,hu⟩ := solves_exists (if j = 0 then I data else S data)
  obtain ⟨v,hv⟩ := solves_exists (I data)
  refine ⟨pack u v, (rowTest_iff ..).mpr ?_⟩
  rw [left_pack,right_pack]; exact ⟨hu,hv⟩

variable [NeZero (q*t+q*t)] [NeZero r] [NeZero m]

theorem question_complexity (fit : Fits g a m (q*t+q*t) r) :
    (∀ x : Input p g a m (q*t+q*t) r, ∃ s, Cert (questions S I m) x s ∧ cost s ≤ p+g) ∧
    (∃ x : Input p g a m (q*t+q*t) r, ∀ s, Cert (questions S I m) x s → p+g ≤ cost s) :=
  global _ fit (questions_total S I)

variable (x : Input p g a m (q*t+q*t) r)

def readBatches (s : Mask p g a m (q*t+q*t) r) (d : ℕ) :=
  let w := decode (s.rows (readIndex s d))
  (leftBatch (q := q) (t := t) w, rightBatch (q := q) (t := t) w)

omit [NeZero m] [NeZero r] in
theorem read_batches (fit : Fits g a m (q*t+q*t) r) (s : Mask p g a m (q*t+q*t) r)
    (hx : Regular x) (hc : Cert (questions S I m) x s) (d : ℕ) (hd : d ≤ 1)
    (bound : cost s ≤ p+g+d) :
    (d = 0 → Solves (S x.data) (readBatches s d).1) ∧ Solves (I x.data) (readBatches s d).2 := by
  obtain ⟨mixed,hw⟩ := read_selector (questions S I m) x s hx hc d hd (by
    simpa [budget,fit.size] using bound)
  obtain ⟨hl,hr⟩ := (rowTest_iff ..).mp hw
  refine ⟨fun h => ?_,hr⟩
  rw [ite_eq_right (mixed h)] at hl
  exact hl

variable [NeZero g] [NeZero a]

def writeBatches (d : ℕ) (u v : Batch q t) :=
  writeMask (questions S I m) x (if d = 0 then ∅ else univ.erase 0)
    (fun j => pack (if j = 0 then v else u) v)

theorem write_batches (fit : Fits g a m (q*t+q*t) r) (d : ℕ) (u v : Batch q t)
    (ok : Regular x → (d = 0 → Solves (S x.data) u) ∧ Solves (I x.data) v) :
    Cert (questions S I m) x (writeBatches S I x d u v) ∧
    cost (writeBatches S I x d u v) ≤ p+g+d := by
  apply writeMask_spec _ _ fit
  · split
    · have := NeZero.pos m
      simp only [card_empty]; omega
    · rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
      omega
  intro hx j hj
  obtain ⟨hs,hi⟩ := ok hx
  apply (rowTest_iff ..).mpr
  rw [left_pack,right_pack]
  refine ⟨?_,hi⟩
  by_cases h : j = 0
  · simpa [h] using hi
  have hd : d = 0 := by
    by_contra e
    simp [e,h] at hj
  simpa [h] using hs hd

#print axioms question_complexity
#print axioms read_batches
#print axioms write_batches
end
end Adjacent
