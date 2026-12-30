module

public import DenseHCOpen

@[expose] public section

namespace DenseHC.Join
open Sum Pad
variable {A H : Type} {F : (A → Bool) → DGraph H} {a b c : H}

/-- Taking out an always-present link respects the same witnessing permutation. -/
private theorem stable_cut {r : (A → Bool) → H → Prop} (h : Stable r) (p : H → Prop)
    (fixed : ∀ i, p i → ∀ x, r x i) : Stable (fun x i => r x i ∧ ¬p i) := by
  intro x
  obtain ⟨e,he,fix⟩ := h x
  refine ⟨e,?_,fun j hj => fix j (fun y => (hj y).1)⟩
  intro j
  have hp : p j ↔ p (e j) := by
    constructor
    · intro hj
      rwa [fix j (fixed j hj)]
    · intro hj
      have eq := e.injective (fix (e j) (fixed _ hj))
      rwa [eq] at hj
  exact and_congr (he j) (not_congr hp)

theorem Ready.uniform_cut (h : Ready F a b c) : Uniform (fun x => cut (F x) a b) := by
  have hh : ∀ i j, link a b i j → ∀ x, F x i j := by
    rintro i j (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.edge
    · exact fun x => h.sym x _ _ (h.edge x)
  exact ⟨fun x i e => h.uniform.simple x i e.1,
    fun i j => (h.uniform.literal i j).withFixed _,
    fun i => stable_cut (h.uniform.row i) (link a b i) (hh i),
    fun j => stable_cut (h.uniform.col j) (fun i => link a b i j) (fun i => hh i j)⟩

abbrev Twice (H : Type) := Added (Added H)

def split (G : DGraph H) (a b : H) : DGraph (Twice H) :=
  cut (subdivide (subdivide G a b) tip (inl a)) (inl tip) tip

private theorem leaf_left (G : DGraph H) (a b : H) : Leaf (split G a b) (inl tip) := by
  have only : ∀ i, split G a b (inl tip) i → i = inl (inl b) := by
    rintro ((i|⟨⟩)|⟨⟩) e
    · have em : i = a ∨ i = b := e.1.1
      rcases em with e'|e'
      · exact False.elim (e.1.2 (.inl ⟨rfl,congrArg inl e'⟩))
      · exact congrArg inl (congrArg inl e')
    · exact False.elim e.1.1
    · exact False.elim (e.2 (.inl ⟨rfl,rfl⟩))
  exact fun i j hi hj => (only i hi).trans (only j hj).symm

private theorem leaf_right (G : DGraph H) (a b : H) : Leaf (split G a b) tip := by
  have only : ∀ i, split G a b tip i → i = inl (inl a) := by
    rintro (i|⟨⟩) e
    · have em : i = tip ∨ i = inl a := e.1
      rcases em with e'|e'
      · exact False.elim (e.2 (.inr ⟨rfl,congrArg inl e'⟩))
      · exact congrArg inl e'
    · exact False.elim e.1
  exact fun i j hi hj => (only i hi).trans (only j hj).symm

structure PathData (G : (A → Bool) → DGraph H) : Prop where
  uniform : Uniform G
  sym : ∀ x, Sym (G x)
  compatible : ∀ x, Compatible (G (fun _ => false)) (G x)

variable [Fintype H]

theorem Ready.path (h : Ready F a b c) : PathData (fun x => split (F x) a b) ∧
    ∀ x, HasPath (split (F x) a b) ↔ Hamiltonian (F x) := by
  have hv := h.more.flip.more
  refine ⟨⟨hv.uniform_cut,?_,?_⟩,?_⟩
  · intro x i j
    exact Pad.symm (a := inl tip) (b := tip) (hv.sym x) (inl i) (inl j)
  · intro x i j k hi hj e
    exact hv.support x i j k hi.1 hj.1 e.1
  · intro x
    exact (hv.open_iff (fun y => leaf_left (F y) a b) (fun y => leaf_right (F y) a b) x).trans
      ((h.more.flip.equiv x).trans (h.equiv x))

theorem Ready.path_order (h : Ready F a b c) (n : ℕ) (size : Fintype.card H + 2 ≤ n) :
    ∃ (W : Type) (_ : Fintype W) (_ : Nonempty W) (G : (A → Bool) → DGraph W),
      Fintype.card W = n ∧ PathData G ∧ ∀ x, HasPath (G x) ↔ Hamiltonian (F x) := by
  generalize he : n - (Fintype.card H + 2) = k
  induction k generalizing H with
  | zero =>
    exact ⟨Twice H,inferInstance,⟨tip⟩,fun x => split (F x) a b,by
      simp only [Twice,Added,Fintype.card_sum,Fintype.card_unit]; omega,h.path⟩
  | succ k ih =>
    have sz : Fintype.card (Added H) = Fintype.card H + 1 := by simp [Added]
    obtain ⟨W,fw,nw,G,hg,p,ok⟩ := ih h.more (by omega) (by omega)
    exact ⟨W,fw,nw,G,hg,p,fun x => (ok x).trans (h.equiv x)⟩

end DenseHC.Join
