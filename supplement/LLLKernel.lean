import LLLTrace

namespace NoisyRecovery.LLL
open NRLLL NRLLL.LLL Matrix Finset

variable {d w W : ℕ} {x : ℚ} {s : State d}

/-- A straight-line scalar output and its verified binary instruction slot
count. `n` bounds the full tree size, not just the critical path. -/
def Emits (w n : ℕ) (x : ℚ) : Prop :=
  ∃ f : Formula, f.valid w ∧ f.depth ≤ 16 ∧ f.size ≤ n ∧ f.val = x

theorem Emits.realized {n} (h : Emits w n x) (hw : 2^16*(w+1) ≤ W) :
    ∃ f : Formula, f.val = x ∧ f.gates W ≤ n * Runtime.unitCost W := by
  obtain ⟨f,hv,hd,hs,he⟩ := h
  exact ⟨f,he,(f.gate_bound hv hd hw).trans (Nat.mul_le_mul_right _ hs)⟩

private theorem load {n} (h : Fits w x) (hn : 1 ≤ n) : Emits w n x :=
  ⟨.atom x,h,by simp [Formula.depth],hn,rfl⟩

theorem pivot_cells {M : QMat d} (h : ∀ i j, Fits w (M i j)) (i j k : Fin d) :
    Emits w 7 (pivotOn M k i j) ∧ Emits w 3 (M i j / M j j) := by
  let a (i j) := Formula.atom (M i j)
  constructor
  · rw [pivotOn, of_apply]; split
    · refine ⟨.sub (a i j) (.div (.mul (a i k) (a k j)) (a k k)), ?_, ?_, ?_, rfl⟩
      · exact ⟨h _ _,⟨h _ _,h _ _⟩,h _ _⟩
      · simp [a, Formula.depth]
      · simp [a, Formula.size]
    · exact load (h i j) (by decide)
  · refine ⟨.div (a i j) (a j j),?_,?_,?_,rfl⟩
    · exact ⟨h i j,h j j⟩
    · simp [a,Formula.depth]
    · simp [a,Formula.size]

/-- Every emitted b, μ and B entry, whether updated or merely copied. -/
def Writes (w : ℕ) (s : State d) :=
  (∀ i j, Emits w 9 (s.b i j)) ∧ (∀ i j, Emits w 19 (s.μ i j)) ∧ (∀ i, Emits w 11 (s.B i))

theorem copy_cells (h : Small w s) : Writes w s :=
  ⟨fun i j => load (Fits.int (h.1 i j)) (by decide), fun i j => load (h.2.1 i j) (by decide),
   fun i => load (h.2.2 i) (by decide)⟩

theorem reduce_cells (h : Small w s) (k l : Fin d) : Writes w (s.reduce k l) := by
  rw [Data.reduce]; split
  case isFalse => exact copy_cells h
  let r := Formula.nearest (.atom (s.μ k l))
  have hr : r.valid w := h.2.1 k l
  refine ⟨fun i j => ?_, fun i j => ?_, (copy_cells h).2.2⟩
  · by_cases e : i = k
    · subst i
      refine ⟨.sub (.atom (s.b k j)) (.mul r (.atom (s.b l j))),?_,?_,?_,?_⟩
      · exact ⟨Fits.int (h.1 _ _),hr,Fits.int (h.1 _ _)⟩
      · simp [Formula.depth,r]
      · simp [Formula.size,r]
      · simp [Formula.val,r]
    · simp only [updateRow_ne e]; exact (copy_cells h).1 i j
  · by_cases e : i = k
    · subst i
      refine ⟨.sub (.atom (s.μ k j)) (.mul r (.atom (s.μ l j))),?_,?_,?_,?_⟩
      · exact ⟨h.2.1 _ _,hr,h.2.1 _ _⟩
      · simp [Formula.depth,r]
      · simp [Formula.size,r]
      · simp [Formula.val,r]
    · simp only [updateRow_ne e]; exact (copy_cells h).2.1 i j

theorem exchange_cells (h : Small w s) (p k : Fin d) : Writes w (s.exchange p k) := by
  let m := Formula.atom (s.μ k p)
  let B := Formula.add (.atom (s.B k)) (.mul (.mul m m) (.atom (s.B p)))
  let ν := Formula.div (.mul m (.atom (s.B p))) B
  have hm : m.valid w := h.2.1 _ _
  have hb : B.valid w := ⟨h.2.2 _,⟨hm,hm⟩,h.2.2 _⟩
  have hv : ν.valid w := ⟨⟨hm,h.2.2 _⟩,hb⟩
  refine ⟨fun i j => (copy_cells h).1 (Equiv.swap p k i) j, fun i j => ?_, fun i => ?_⟩
  · let a := Formula.atom (s.μ (Equiv.swap p k i) k)
    let b := Formula.atom (s.μ (Equiv.swap p k i) p)
    let t := Formula.sub b (.mul m a)
    have ht : t.valid w := ⟨h.2.1 _ _,hm,h.2.1 _ _⟩
    simp only [Data.exchange, of_apply, submatrix_apply, id_eq]; split
    · refine ⟨.add a (.mul ν t),?_,?_,?_,?_⟩
      · exact ⟨h.2.1 _ _,hv,ht⟩
      · simp [Formula.depth,a,b,ν,t,B,m]
      · simp [Formula.size,a,b,ν,t,B,m]
      · simp [Formula.val,a,b,ν,t,B,m,sq]
    · split
      · exact ⟨t,ht,by simp [Formula.depth,t,a,b,m],by simp [Formula.size,t,a,b,m],rfl⟩
      · exact (copy_cells h).2.1 _ _
  · simp only [Data.exchange]; split
    · exact ⟨B,hb,by simp [Formula.depth,B,m],by simp [Formula.size,B,m],by simp [Formula.val,B,m,sq]⟩
    · split
      · refine ⟨.div (.mul (.atom (s.B p)) (.atom (s.B k))) B,?_,?_,?_,?_⟩
        · exact ⟨⟨h.2.2 _,h.2.2 _⟩,hb⟩
        · simp [Formula.depth,B,m]
        · simp [Formula.size,B,m]
        · simp [Formula.val,B,m,sq]
      · exact (copy_cells h).2.2 i

end NoisyRecovery.LLL

#print axioms NoisyRecovery.LLL.reduce_cells
#print axioms NoisyRecovery.LLL.exchange_cells
