module

public import DenseHCBranch

@[expose] public section

namespace DenseHC.Factor.Assign
open Finset
open scoped Classical

variable {I V : Type}

/-- Eligibility is computed once, from the unmodified provisional labels. -/
structure Menu (V I : Type) where
  row : V → I → Prop
  col : V → I → Prop

def eligible (G : DGraph V) (q : Labels V I) (A : ℝ) : Menu V I :=
  ⟨fun i a => A ≤ outTo G i (q.Y a),fun i a => A ≤ inFrom G i (q.X a)⟩

def LegalAssignment (m : Menu V I) (p : Labels V I) :=
  (∀ i, m.row i (p.row i)) ∧ (∀ i, m.col i (p.col i))

noncomputable def net (p : Labels V I) (a : I) := size (p.X a) - size (p.Y a)

noncomputable def excess (p : Labels V I) (s : Finset I) :=
  size (fun i => p.row i ∈ s) - size (fun i => p.col i ∈ s)

def available (m : V → I → Prop) (p : V → I) (a b : I) := ∃ i, p i = a ∧ m i b

def residual (m : Menu V I) (p : Labels V I) : DGraph I := fun a b =>
  available m.row p.row a b ∨ available m.col p.col b a

abbrev Plan (I : Type) := (I → I) × (I → I)

def Valid (m : V → I → Prop) (p : V → I) (f : I → I) :=
  ∀ a, f a = a ∨ available m p a (f a)

noncomputable def setAt (f : I → I) (a b i : I) := if i = a then b else f i

variable [Fintype I]

noncomputable def shift (f : I → I) (s : Finset I) := ∑ i, (ind (f i ∈ s) - ind (i ∈ s))

structure Route (m : Menu V I) (p : Labels V I) (a b : I) (f : Plan I) : Prop where
  row : Valid m.row p.row f.1
  col : Valid m.col p.col f.2
  change : ∀ s, shift f.1 s - shift f.2 s = ind (b ∈ s) - ind (a ∈ s)

def Augment (m : Menu V I) (p : Labels V I) (f : Plan I) :=
  ∃ a b, 0 < net p a ∧ net p b < 0 ∧ Route m p a b f

variable {m : Menu V I} {p q : Labels V I} {a b : I} {f : Plan I}

theorem shift_set (f : I → I) (a b : I) (s : Finset I) :
    shift (setAt f a b) s = shift f s + ind (b ∈ s) - ind (f a ∈ s) := by
  have eq : shift (setAt f a b) s - shift f s = ind (b ∈ s) - ind (f a ∈ s) := by
    unfold shift
    rw [← sum_sub_distrib,sum_eq_single a]
    · simp [setAt]
    · intro i _ ne; simp [setAt,ne]
    · simp
  linarith

omit [Fintype I] in
theorem Valid.set {M : V → I → Prop} {r : V → I} {g : I → I} (h : Valid M r g)
    (e : available M r a b) : Valid M r (setAt g a b) := by
  intro i
  by_cases hi : i = a
  · subst i; exact Or.inr (by simpa [setAt] using e)
  · simpa [setAt,hi] using h i

/-- A residual route stores just one move for each old label on each shore.
This suffices for a simple path and is a constant alphabet. -/
def Reached (m : Menu V I) (p : Labels V I) (S : Finset I) (b : I) :=
  ∃ a f, 0 < net p a ∧ Route m p a b f ∧ f.1 b = b ∧
    ∀ i ∉ S, f.1 i = i ∧ f.2 i = i

theorem Reached.seed (m : Menu V I) (positive : 0 < net p a) (S : Finset I) :
    Reached m p S a := by
  exact ⟨a,(id,id),positive,⟨fun _ => Or.inl rfl,fun _ => Or.inl rfl,fun _ => by simp⟩,
    rfl,fun _ _ => ⟨rfl,rfl⟩⟩

theorem Reached.mono {S T : Finset I} (h : Reached m p S b) (sub : S ⊆ T) : Reached m p T b := by
  obtain ⟨x,g,pos,r,idle,out⟩ := h
  exact ⟨x,g,pos,r,idle,fun i hi => out i (fun e => hi (sub e))⟩

theorem Reached.extend {S : Finset I} (h : Reached m p S a) (ha : a ∈ S) (hb : b ∉ S)
    (e : residual m p a b) : Reached m p (insert b S) b := by
  obtain ⟨x,g,pos,r,idle,out⟩ := h
  have ne : b ≠ a := fun t => hb (t.symm ▸ ha)
  rcases e with row|col
  · refine ⟨x,(setAt g.1 a b,g.2),pos,⟨r.row.set row,r.col,?_⟩,?_,?_⟩
    · intro s; simp only [shift_set,idle]; linarith [r.change s]
    · simpa [setAt,ne] using (out b hb).1
    · intro i hi
      have h' := out i (fun e => hi (mem_insert_of_mem e))
      have ia : i ≠ a := fun he => hi (mem_insert_of_mem (he.symm ▸ ha))
      simpa [setAt,ia] using h'
  · refine ⟨x,(g.1,setAt g.2 b a),pos,⟨r.row,r.col.set col,?_⟩,(out b hb).1,?_⟩
    · intro s; simp only [shift_set,(out b hb).2]; linarith [r.change s]
    · intro i hi
      have h' := out i (fun e => hi (mem_insert_of_mem e))
      have ib : i ≠ b := fun he => hi (mem_insert.mpr (Or.inl he))
      simpa [setAt,ib] using h'

theorem reached_cut (m : Menu V I) (p : Labels V I) :
    ∃ S : Finset I, (∀ a ∈ S, Reached m p S a) ∧ (∀ a, 0 < net p a → a ∈ S) ∧
      ∀ a ∈ S, ∀ b, residual m p a b → b ∈ S := by
  let sets := univ.filter fun S : Finset I => ∀ i ∈ S, Reached m p S i
  have empty : (∅ : Finset I) ∈ sets := mem_filter.mpr ⟨mem_univ _,by simp⟩
  obtain ⟨S,hs,largest⟩ := exists_max_image sets Finset.card ⟨_,empty⟩
  have good := (mem_filter.mp hs).2
  have maximal : ∀ i, Reached m p (insert i S) i → i ∈ S := by
    intro i hi
    by_contra miss
    have extend : insert i S ∈ sets := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|old
      · exact hi
      · exact (good _ old).mono (subset_insert _ _)
    have lt := largest _ extend
    rw [card_insert_of_notMem miss] at lt
    omega
  refine ⟨S,good,fun i pos => maximal i (Reached.seed _ pos _),?_⟩
  intro a ha b e
  exact Classical.byContradiction fun miss => miss (maximal b ((good _ ha).extend ha miss e))

end DenseHC.Factor.Assign
