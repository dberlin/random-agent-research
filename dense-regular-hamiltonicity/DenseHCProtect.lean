module

public import DenseHCForestEdit
public import DenseHCRich

@[expose] public section

namespace DenseHC.Factor
open scoped Classical
open Finset

variable {V I : Type}

/-- Neither incoming nor outgoing incidences at a frozen physical vertex may
change. The condition refers to the whole forest, not just to one parent. -/
def Frozen (F Q : DGraph V) (B : Finset V) : Prop :=
  ∀ i j, i ∈ B ∨ j ∈ B → (F i j ↔ Q i j)

variable {F Q J : DGraph V} {p : Labels V I} {B : Finset V}

theorem Frozen.ends (h : Frozen F Q B) {i : V} (hi : i ∈ B) : EndRow F i ↔ EndRow Q i :=
  forall_congr' fun j => not_congr (h i j (Or.inl hi))

theorem Frozen.starts (h : Frozen F Q B) {i : V} (hi : i ∈ B) : StartCol F i ↔ StartCol Q i :=
  forall_congr' fun j => not_congr (h j i (Or.inr hi))

theorem Frozen.trans {C : Finset V} (h : Frozen F Q B) (g : Frozen Q J C) (sub : B ⊆ C) :
    Frozen F J B := fun i j e => (h _ _ e).trans (g i j (e.imp (fun a => sub a) (fun a => sub a)))

theorem Forest.from_ends (h : Forest F) {P : V → Prop}
    (along : ∀ i j, F i j → (P i ↔ P j)) (ends : ∀ i, EndRow F i → P i) : ∀ i, P i := by
  have step : ∀ i, ¬ P i → ∃ j, F i j ∧ ¬ P j := by
    intro i hi
    by_contra! hn
    exact hi (ends i (fun j he => hi ((along _ _ he).mpr (hn j he))))
  exact fun i => Classical.byContradiction (h.acyclic _ step i)

/-- It suffices to preserve the old incident vertices and one original
singleton wire for each intrinsic label pair. -/
theorem wired_refine {g : I → I} {E : DGraph I} (hc : Components E g)
    (hw : Wired (p.map g) J) (hq : Forest Q)
    (frozen : ∀ i, ¬ Isolate J i → ∀ j, (J i j ↔ Q i j) ∧ (J j i ↔ Q j i))
    (cells : ∀ i, Isolate J i → SupportedCell p Q i)
    (links : ∀ a b, E a b → ∃ x y, Isolate J x ∧ Isolate J y ∧ Q x y ∧
      StartCol Q x ∧ EndRow Q y ∧ p.row x = a ∧ p.col y = b) : Wired p Q := by
  intro P L along ends starts
  have same : ∀ i, Isolate J i → (L (p.row i) ↔ L (p.col i)) :=
    fun i hi => (cells i hi).agree ends starts
  have stable : ∀ a b, E a b → (L a ↔ L b) := by
    intro a b e
    obtain ⟨x,y,hx,hy,he,sx,ey,r,c⟩ := links a b e
    rw [← r,← c]
    exact (same _ hx).trans ((starts x sx).symm.trans
      ((along x y he).trans ((ends y ey).trans (same _ hy))))
  have lift : ∀ a, L a ↔ L (g a) := fun a => hc.least L stable a _ (hc.idem a).symm
  let P' := fun i => if Isolate J i then L (p.row i) else P i
  have wire : ∀ i j, J i j → (P' i ↔ P' j) := by
    intro i j he
    have ni : ¬ Isolate J i := fun h => h.1 _ he
    have nj : ¬ Isolate J j := fun h => h.2 _ he
    simp only [P',ite_eq_right ni,ite_eq_right nj]
    exact along _ _ ((frozen i ni j).1.mp he)
  have er : ∀ i, EndRow J i → (P' i ↔ L ((p.map g).row i)) := by
    intro i hi
    refine Iff.trans ?_ (lift (p.row i))
    by_cases h : Isolate J i
    · simp [P',h]
    · simp only [P',ite_eq_right h]
      exact ends _ (fun j he => hi _ ((frozen _ h j).1.mpr he))
  have sc : ∀ i, StartCol J i → (P' i ↔ L ((p.map g).col i)) := by
    intro i hi
    refine Iff.trans ?_ (lift (p.col i))
    by_cases h : Isolate J i
    · simp only [P',ite_eq_left h]; exact same _ h
    · simp only [P',ite_eq_right h]
      exact starts _ (fun j he => hi _ ((frozen _ h j).2.mpr he))
  have prop := hw P' L wire er sc
  have endeq : ∀ i, EndRow Q i → (P i ↔ P' i) := by
    intro i hi
    by_cases h : Isolate J i
    · simp only [P',ite_eq_left h]; exact ends i hi
    · simp [P',h]
  intro v w hv
  by_contra hn
  have all : ∀ i, P' i → P i := by
    intro i hi
    exact hq.from_ends along (fun j hj => (endeq _ hj).mpr (prop i j hi)) i
  have none : ∀ i, ¬ P i := by
    apply hq.from_ends (fun i j e => not_congr (along i j e))
    intro i hi hp
    exact hn (all w (prop i w ((endeq _ hi).mp hp)))
  exact none _ hv

variable [Fintype I]

theorem reserve_cells (p : Labels V I) (J : DGraph V) :
    ∃ B : Finset V, B.card ≤ Fintype.card (I × I) ∧ ∀ i, Isolate J i →
      ∃ x ∈ B, Isolate J x ∧ p.row x = p.row i ∧ p.col x = p.col i := by
  have pick : ∀ t : I × I, ∃ S : Finset V, S.card ≤ 1 ∧
      ((∃ i, Isolate J i ∧ p.row i = t.1 ∧ p.col i = t.2) →
      ∃ i ∈ S, Isolate J i ∧ p.row i = t.1 ∧ p.col i = t.2) := by
    intro t
    by_cases h : ∃ i, Isolate J i ∧ p.row i = t.1 ∧ p.col i = t.2
    · obtain ⟨i,hi⟩ := h
      exact ⟨{i},by simp,fun _ => ⟨i,mem_singleton_self _,hi⟩⟩
    · exact ⟨∅,by simp,fun h' => (h h').elim⟩
  choose S hs using pick
  refine ⟨univ.biUnion S,?_,?_⟩
  · calc
      _ ≤ ∑ t, (S t).card := card_biUnion_le
      _ ≤ ∑ _t : I × I, 1 := sum_le_sum fun t _ => (hs t).1
      _ = _ := by simp
  · intro i hi
    obtain ⟨x,hx,he⟩ := (hs (p.row i,p.col i)).2 ⟨i,hi,rfl,rfl⟩
    exact ⟨x,mem_biUnion.mpr ⟨_,mem_univ _,hx⟩,he⟩

end DenseHC.Factor
