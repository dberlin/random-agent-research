module

public import DenseHCOrbit

@[expose] public section

namespace DenseHC.Factor
open scoped Classical

variable {V I : Type}

/-- Unoccupied rows (at path ends) and columns (at starts). -/
def EndRow (F : DGraph V) (i : V) : Prop := ∀ j, ¬ F i j

def StartCol (F : DGraph V) (j : V) : Prop := ∀ i, ¬ F i j

structure Partial (F : DGraph V) : Prop where
  row : ∀ {i j k}, F i j → F i k → j = k
  col : ∀ {i j k}, F j i → F k i → j = k

structure Forest (F : DGraph V) : Prop extends Partial F where
  acyclic : ∀ P : V → Prop, (∀ i, P i → ∃ j, F i j ∧ P j) → ∀ i, ¬ P i

variable (p : Labels V I) (F : DGraph V)

abbrev FreeR (a : I) := {i // EndRow F i ∧ p.row i = a}
abbrev FreeC (a : I) := {j // StartCol F j ∧ p.col j = a}

def Balanced : Prop := ∀ a, Nat.card (FreeR p F a) = Nat.card (FreeC p F a)

/-- A two-coloring constant on each path, and agreeing with labels on its two
exposed ends, must be constant on physical vertices. This is wire connectivity
on the incident labels; no path enumeration or choice of an Euler order. -/
def Wired : Prop :=
  ∀ (P : V → Prop) (L : I → Prop), (∀ i j, F i j → (P i ↔ P j)) →
    (∀ i, EndRow F i → (P i ↔ L (p.row i))) →
    (∀ j, StartCol F j → (P j ↔ L (p.col j))) → ∀ i j, P i → P j

/-- A completed permutation, before loop deletion. -/
def Completion (f : V → V) : Prop :=
  Function.Injective f ∧ ∀ i, F i (f i) ∨
    (EndRow F i ∧ StartCol F (f i) ∧ p.row i = p.col (f i))

variable {p F} {f : V → V}

theorem Completion.fixed (h : Completion p F f) {i j : V} (he : F i j)
    (hp : Partial F) : f i = j := by
  rcases h.2 i with hi|hi
  · exact hp.row hi he
  · exact (hi.1 _ he).elim

theorem Balanced.complete [Fintype V] (h : Balanced p F) (hp : Partial F) :
    ∃ f, Completion p F f := by
  let e : ∀ a, FreeR p F a ≃ FreeC p F a := fun a =>
    Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using h a)
  have chooseRow : ∀ i, ∃ j, F i j ∨ ∃ hi : EndRow F i,
      (e (p.row i) ⟨i, hi, rfl⟩).val = j := by
    intro i
    by_cases hi : EndRow F i
    · exact ⟨_, Or.inr ⟨hi, rfl⟩⟩
    · simp only [EndRow, not_forall, not_not] at hi
      obtain ⟨j,hj⟩ := hi
      exact ⟨j, Or.inl hj⟩
  choose f hf using chooseRow
  have free : ∀ (i : V) (hi : EndRow F i), StartCol F (f i) ∧ p.row i = p.col (f i) := by
    intro i hi
    rcases hf i with he|⟨hr, he⟩
    · exact (hi _ he).elim
    · rw [← he]
      exact ⟨(e (p.row i) ⟨i, hr, rfl⟩).property.1, (e (p.row i) ⟨i, hr, rfl⟩).property.2.symm⟩
  refine ⟨f, ?_, fun i => ?_⟩
  · intro i j hij
    rcases hf i with h₁|⟨hi, e₁⟩ <;> rcases hf j with h₂|⟨hj, e₂⟩
    · exact hp.col (hij ▸ h₁) h₂
    · exact ((free _ hj).1 _ (hij ▸ h₁)).elim
    · exact ((free _ hi).1 _ (hij.symm ▸ h₂)).elim
    · have hlabel := (free i hi).2.trans ((congrArg p.col hij).trans (free j hj).2.symm)
      have e' : ∀ a b : I, ∀ x : FreeR p F a, ∀ y : FreeR p F b,
          a = b → (e a x).val = (e b y).val → x.val = y.val := by
        intro a b x y he heq
        subst b
        exact congrArg Subtype.val ((e a).injective (Subtype.ext heq))
      exact e' _ _ _ _ hlabel (e₁.trans (hij.trans e₂.symm))
  · rcases hf i with he|⟨hi,_⟩
    · exact Or.inl he
    · exact Or.inr ⟨hi, free i hi⟩

theorem Completion.swap (h : Completion p F f) {a b : V} (ha : EndRow F a)
    (hb : EndRow F b) (e : p.row a = p.row b) : Completion p F (exchange f a b) := by
  have fresh : ∀ i, EndRow F i → StartCol F (f i) ∧ p.row i = p.col (f i) := by
    intro i hi
    exact ((h.2 i).resolve_left (hi _)).2
  constructor
  · have eq : exchange f a b = f ∘ Equiv.swap a b := by
      funext i
      by_cases ia : i = a
      · subst i; simp [exchange]
      by_cases ib : i = b
      · subst i; simp [exchange, ia]
      simp [exchange, ia, ib, Equiv.swap_apply_of_ne_of_ne ia ib]
    rw [eq]
    exact h.1.comp (Equiv.swap a b).injective
  · intro i
    by_cases ia : i = a
    · subst i
      rw [exchange, ite_eq_left rfl]
      exact Or.inr ⟨ha, (fresh _ hb).1, e.trans (fresh _ hb).2⟩
    by_cases ib : i = b
    · subst i
      rw [exchange, ite_eq_right ia, ite_eq_left rfl]
      exact Or.inr ⟨hb, (fresh _ ha).1, e.symm.trans (fresh _ ha).2⟩
    simpa only [exchange, ite_eq_right ia, ite_eq_right ib] using h.2 i

theorem Wired.join [Fintype V] [Nonempty V] (hw : Wired p F) (hb : Balanced p F)
    (hp : Partial F) : ∃ f, Completion p F f ∧ OneCycle f := by
  let v := Classical.arbitrary V
  apply join_cycles v _ (hb.complete hp) (fun _ h => h.1)
  intro g hg P hc hv hn
  let L := fun a => ∃ i, EndRow F i ∧ p.row i = a ∧ P i
  have inv : ∀ i, P i ↔ P (g i) := fun i => ⟨hc i, hc.back hg.1 i⟩
  by_cases h : ∃ b, EndRow F b ∧ L (p.row b) ∧ ¬ P b
  · obtain ⟨b,hb',⟨a,ha,he,hpa⟩,hpb⟩ := h
    exact ⟨a,b,hpa,hpb,hg.swap ha hb' he⟩
  have row : ∀ i, EndRow F i → (P i ↔ L (p.row i)) := by
    intro i hi
    exact ⟨fun hpi => ⟨i,hi,rfl,hpi⟩, fun hl =>
      Classical.byContradiction fun hn' => h ⟨i,hi,hl,hn'⟩⟩
  have col : ∀ j, StartCol F j → (P j ↔ L (p.col j)) := by
    intro j hj
    obtain ⟨i,rfl⟩ := Finite.injective_iff_surjective.mp hg.1 j
    obtain ⟨he, _, eq⟩ := (hg.2 i).resolve_left (hj _)
    rw [← eq, ← inv]
    exact row i he
  obtain ⟨b, hnb⟩ := hn
  exact (hnb (hw P L (fun i _ e => (hg.fixed e hp) ▸ inv i) row col v b hv)).elim

end DenseHC.Factor
