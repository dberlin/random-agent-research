module

public import ToeplitzWrite

@[expose] public section
noncomputable section
namespace PartialComposition.Isolation.Toeplitz
open scoped Classical
variable {M n : ℕ}

lemma present (x : Input (levels M) × Fin M) :
    x ∈ kept M ↔ pick (names (fit M)) x.1 x.2 = true := by
  rw [kept,List.mem_filter]
  exact and_iff_right (complete x.1 x.2)

def readIndex (j : Fin (kept M).length) : Index M :=
  ⟨(kept M).get j,(present _).mp (List.get_mem _ _)⟩

lemma distinct {A : Type} (l : List A) (nd : l.Nodup) : Function.Injective l.get := by
  induction l with
  | nil =>
    intro i
    exact Fin.elim0 i
  | cons a l ih =>
    obtain ⟨notin,tail⟩ := List.nodup_cons.mp nd
    intro i j
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact fun _ => rfl
    · rename_i j
      intro h
      change a = l.get j at h
      exact (notin (List.mem_iff_get.mpr ⟨j,h.symm⟩)).elim
    · rename_i i
      intro h
      change l.get i = a at h
      exact (notin (List.mem_iff_get.mpr ⟨i,h⟩)).elim
    · rename_i i j
      intro h
      change l.get i = l.get j at h
      exact congrArg Fin.succ (ih tail h)

def sequence (M : ℕ) : Fin (kept M).length ≃ Index M :=
  Equiv.ofBijective readIndex <| by
    constructor
    · have nd : (kept M).Nodup := (once _ _).filter _
      intro i j h
      exact distinct (kept M) nd (congrArg Subtype.val h)
    intro e
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp ((present _).mpr e.property)
    exact ⟨i,Subtype.ext eq⟩

private lemma ordered {A B : Type} (l : List A) (f : A → B) (g : Fin l.length → B)
    (h : ∀ i, f (l.get i) = g i) : l.map f = List.ofFn g := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_map,List.getElem_ofFn]
  exact h ⟨i,by simpa using hi⟩

private lemma read_order (j : Fin (kept M).length) : sequence M j = readIndex j := rfl

/-- The bijection is a specification of occurrence order, never an
    input to the enumerator. It preserves even repeated conjunctions. -/
theorem printed (F : Bank n M) :
    (generate F).map description = List.ofFn (fun j =>
      let e := sequence M j
      (color e,terms (input F) e)) := by
  rw [generated,List.map_map]
  refine ordered (kept M) _ _ ?_
  intro j
  rw [read_order]
  exact record_eq F (readIndex j)

lemma generated_size (F : Bank n M) (h : 0 < M) : (generate F).length ≤ (4*M)^5*M := by
  rw [generated,List.length_map]
  have eq := Fintype.card_congr (sequence M)
  rw [Fintype.card_fin] at eq
  exact eq.le.trans (count h)

end PartialComposition.Isolation.Toeplitz
