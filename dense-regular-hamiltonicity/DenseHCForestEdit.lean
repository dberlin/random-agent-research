module

public import DenseHCDeficit

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V I : Type} {F Q : DGraph V} {i j : V}

def addArc (F : DGraph V) (i j : V) : DGraph V := fun x y => F x y ∨ (x = i ∧ y = j)

def dropArc (F : DGraph V) (i j : V) : DGraph V := fun x y => F x y ∧ (x,y) ≠ (i,j)

theorem Forest.sub (h : Forest F) (sub : Contains F Q) : Forest Q := by
  refine ⟨⟨fun e g => h.row (sub _ _ e) (sub _ _ g),
    fun e g => h.col (sub _ _ e) (sub _ _ g)⟩, ?_⟩
  intro P hp
  apply h.acyclic P
  intro x hx
  obtain ⟨y,he,hy⟩ := hp _ hx
  exact ⟨y,sub _ _ he,hy⟩

theorem Forest.drop (h : Forest F) (i j : V) : Forest (dropArc F i j) :=
  h.sub fun _ _ e => e.1

/-- A sufficient local test avoiding even a join of two nontrivial paths.
Either the tail has no predecessor or the head has no successor. -/
theorem Forest.add (h : Forest F) (hi : EndRow F i) (hj : StartCol F j) (ne : i ≠ j)
    (safe : StartCol F i ∨ EndRow F j) : Forest (addArc F i j) := by
  constructor
  · constructor
    · rintro x y z (e|⟨rfl,rfl⟩) (g|⟨e₁,e₂⟩)
      · exact h.row e g
      · exact (hi _ (e₁ ▸ e)).elim
      · exact (hi _ g).elim
      · exact e₂.symm
    · rintro x y z (e|⟨rfl,rfl⟩) (g|⟨e₁,e₂⟩)
      · exact h.col e g
      · exact (hj _ (e₂ ▸ e)).elim
      · exact (hj _ g).elim
      · exact e₁.symm
  · intro P hp
    have old : ∀ x, P x → x ≠ i → ∃ y, F x y ∧ P y := by
      intro x hx hne
      obtain ⟨y,e,hy⟩ := hp x hx
      exact ⟨y,e.resolve_right (fun he => hne he.1),hy⟩
    have absent : ¬ P i := by
      intro pi
      obtain ⟨y,e,hy⟩ := hp i pi
      have ey := (e.resolve_left (hi _)).2
      have pj : P j := ey ▸ hy
      rcases safe with left|right
      · have closes : ∀ x, P x ∧ x ≠ i → ∃ y, F x y ∧ (P y ∧ y ≠ i) := by
          intro x hx
          obtain ⟨z,ez,hz⟩ := old x hx.1 hx.2
          exact ⟨z,ez,hz,fun eq => left x (eq ▸ ez)⟩
        exact h.acyclic _ closes j ⟨pj,ne.symm⟩
      · obtain ⟨z,ez,_⟩ := old j pj ne.symm
        exact right z ez
    exact h.acyclic _ (fun x hx => old x hx (fun e => absent (e ▸ hx)))

theorem drop_free (h : Partial F) (e : F i j) :
    EndRow (dropArc F i j) i ∧ StartCol (dropArc F i j) j :=
  ⟨fun _ he => he.2 (Prod.ext rfl (h.row he.1 e)),
   fun _ he => he.2 (Prod.ext (h.col he.1 e) rfl)⟩

theorem restore (e : F i j) : addArc (dropArc F i j) i j = F := by
  funext x y
  apply propext
  constructor
  · rintro (⟨he,_⟩|⟨rfl,rfl⟩)
    · exact he
    · exact e
  · intro he
    by_cases eq : (x,y) = (i,j)
    · exact Or.inr (Prod.mk.inj eq)
    · exact Or.inl ⟨he,eq⟩

theorem add_ends (F : DGraph V) (i j a : V) :
    EndRow (addArc F i j) a ↔ EndRow F a ∧ a ≠ i := by
  exact ⟨fun h => ⟨fun _ he => h _ (Or.inl he),fun e => h j (Or.inr ⟨e,rfl⟩)⟩,
    fun h _ he => he.elim (h.1 _) (fun e => h.2 e.1)⟩

theorem add_starts (F : DGraph V) (i j a : V) :
    StartCol (addArc F i j) a ↔ StartCol F a ∧ a ≠ j := by
  exact ⟨fun h => ⟨fun _ he => h _ (Or.inl he),fun e => h i (Or.inr ⟨rfl,e⟩)⟩,
    fun h _ he => he.elim (h.1 _) (fun e => h.2 e.2)⟩

variable [Fintype V]

theorem size_removed (X : V → Prop) (a : V) :
    size (fun i => X i ∧ i ≠ a) = size X - ind (X a) := by
  have one : size (fun i => X i ∧ i = a) = ind (X a) := by
    rw [size_sum]
    rw [Finset.sum_eq_single a]
    · simp
    · intro x _ h; simp [ind,h]
    · simp
  have e := size_partition X (fun i => i = a)
  rw [one] at e
  linarith

theorem deficit_add (p : Labels V I) (S : I → Prop) (hi : EndRow F i) (hj : StartCol F j) :
    deficit p (addArc F i j) S = deficit p F S - ind (S (p.row i)) + ind (S (p.col j)) := by
  have hr : size (fun v => EndRow (addArc F i j) v ∧ S (p.row v)) =
      size (fun v => EndRow F v ∧ S (p.row v)) - ind (S (p.row i)) := by
    simpa only [add_ends,hi,true_and,and_right_comm] using
      size_removed (fun v => EndRow F v ∧ S (p.row v)) i
  have hc : size (fun v => StartCol (addArc F i j) v ∧ S (p.col v)) =
      size (fun v => StartCol F v ∧ S (p.col v)) - ind (S (p.col j)) := by
    simpa only [add_starts,hj,true_and,and_right_comm] using
      size_removed (fun v => StartCol F v ∧ S (p.col v)) j
  unfold deficit
  rw [hr,hc]
  ring

theorem deficit_drop (p : Labels V I) (S : I → Prop) (h : Partial F) (e : F i j) :
    deficit p (dropArc F i j) S = deficit p F S + ind (S (p.row i)) - ind (S (p.col j)) := by
  obtain ⟨hi,hj⟩ := drop_free h e
  have eq := deficit_add p S hi hj
  rw [restore e] at eq
  linarith

theorem arc_add (F : DGraph V) (i j : V) : arcCount (addArc F i j) ≤ arcCount F + 1 := by
  rw [← size_single (i,j)]
  apply size_union_le
  rintro ⟨x,y⟩ (he|he)
  · exact Or.inl he
  · exact Or.inr (Prod.ext he.1 he.2)

end DenseHC.Factor
