module

public import DenseHCController

@[expose] public section

namespace DenseHC
open Sum

/-- A budgeted exact-one encoding of a predicate on the public wires X.
    Private bits, lists and literal occurrences all count against the budget. -/
def Encoded {X : Type} (P : (X → Bool) → Prop) (n : ℕ) : Prop :=
  ∃ (Y O M : Type) (_ : Fintype Y) (_ : Fintype O) (_ : Fintype M)
    (owner : O → M) (pin : O → (X ⊕ Y) × Bool),
    Fintype.card Y + Fintype.card O + Fintype.card M ≤ n ∧
    ∀ x, P x ↔ ∃ y, ∀ m, ∃! o, owner o = m ∧ Lit (Sum.elim x y) (pin o)

namespace Encoded
variable {X Y O M D K : Type} {P Q : (X → Bool) → Prop} {n k : ℕ}

theorem congr (h : Encoded P n) (eq : ∀ x, P x ↔ Q x) : Encoded Q n := by
  rw [← show P = Q from funext fun x => propext (eq x)]
  exact h

theorem raw [Fintype O] [Fintype M] (owner : O → M) (pin : O → X × Bool) :
    Encoded (fun x => ∀ m, ∃! o, owner o = m ∧ Lit x (pin o)) (Fintype.card O + Fintype.card M) := by
  refine ⟨Empty,O,M,inferInstance,inferInstance,inferInstance,owner,
    fun o => (inl (pin o).1,(pin o).2),by simp,?_⟩
  intro x
  exact ⟨fun h => ⟨Empty.elim,h⟩,fun ⟨_,h⟩ => h⟩

theorem combine (h : Encoded P n) (g : Encoded Q k) : Encoded (fun x => P x ∧ Q x) (n+k) := by
  obtain ⟨Y,O,M,fy,fo,fm,a,b,hw,hp⟩ := h
  obtain ⟨Z,D,K,fz,fd,fk,c,d,ht,hq⟩ := g
  let pin : O ⊕ D → (X ⊕ (Y ⊕ Z)) × Bool := Sum.elim
    (fun i => (Sum.map id inl (b i).1,(b i).2)) (fun i => (Sum.map id inr (d i).1,(d i).2))
  refine ⟨Y ⊕ Z,O ⊕ D,M ⊕ K,inferInstance,inferInstance,inferInstance,Sum.map a c,pin,?_,?_⟩
  · simp only [Fintype.card_sum]
    omega
  intro x
  have left (u : Y ⊕ Z → Bool) (i : O) : Lit (Sum.elim x u) (pin (inl i)) ↔
      Lit (Sum.elim x (u ∘ inl)) (b i) := by
    simp only [Lit,pin,Sum.elim_inl]
    cases (b i).1 <;> rfl
  have right (u : Y ⊕ Z → Bool) (i : D) : Lit (Sum.elim x u) (pin (inr i)) ↔
      Lit (Sum.elim x (u ∘ inr)) (d i) := by
    simp only [Lit,pin,Sum.elim_inr]
    cases (d i).1 <;> rfl
  change (P x ∧ Q x) ↔ _
  rw [hp,hq]
  constructor
  · rintro ⟨⟨y,hy⟩,⟨z,hz⟩⟩
    refine ⟨Sum.elim y z,?_⟩
    rintro (m|l)
    · obtain ⟨i,⟨hi,he⟩,hu⟩ := hy m
      refine ⟨inl i,⟨congrArg inl hi,(left (Sum.elim y z) i).mpr he⟩,?_⟩
      rintro (j|j) ⟨hj,hj'⟩
      · exact congrArg inl (hu j ⟨inl.inj hj,(left (Sum.elim y z) j).mp hj'⟩)
      · contradiction
    · obtain ⟨i,⟨hi,he⟩,hu⟩ := hz l
      refine ⟨inr i,⟨congrArg inr hi,(right (Sum.elim y z) i).mpr he⟩,?_⟩
      rintro (j|j) ⟨hj,hj'⟩
      · contradiction
      · exact congrArg inr (hu j ⟨inr.inj hj,(right (Sum.elim y z) j).mp hj'⟩)
  · rintro ⟨u,hu⟩
    refine ⟨⟨u ∘ inl,?_⟩,⟨u ∘ inr,?_⟩⟩
    · intro m
      obtain ⟨i|i,⟨hi,he⟩,uniq⟩ := hu (inl m)
      · refine ⟨i,⟨inl.inj hi,(left u i).mp he⟩,?_⟩
        rintro j ⟨hj,hj'⟩
        exact inl.inj (uniq (inl j) ⟨congrArg inl hj,(left u j).mpr hj'⟩)
      · contradiction
    · intro l
      obtain ⟨i|i,⟨hi,he⟩,uniq⟩ := hu (inr l)
      · contradiction
      · refine ⟨i,⟨inr.inj hi,(right u i).mp he⟩,?_⟩
        rintro j ⟨hj,hj'⟩
        exact inr.inj (uniq (inr j) ⟨congrArg inr hj,(right u j).mpr hj'⟩)

theorem hide [Fintype Y] {P : (X ⊕ Y → Bool) → Prop} (h : Encoded P n) :
    Encoded (fun x => ∃ y, P (Sum.elim x y)) (Fintype.card Y+n) := by
  obtain ⟨Z,O,M,fz,fo,fm,a,b,hw,hp⟩ := h
  let pin := fun i => ((Equiv.sumAssoc X Y Z) (b i).1,(b i).2)
  refine ⟨Y ⊕ Z,O,M,inferInstance,fo,fm,a,pin,?_,?_⟩
  · rw [Fintype.card_sum]
    omega
  intro x
  have law (u : Y ⊕ Z → Bool) (i : O) : Lit (Sum.elim x u) (pin i) ↔
      Lit (Sum.elim (Sum.elim x (u ∘ inl)) (u ∘ inr)) (b i) := by
    simp only [pin,Lit]
    rcases (b i).1 with (_|_)|_ <;> rfl
  simp only [hp,law]
  constructor
  · rintro ⟨y,z,h⟩
    exact ⟨Sum.elim y z,h⟩
  · rintro ⟨u,h⟩
    exact ⟨u ∘ inl,u ∘ inr,h⟩

end Encoded
end DenseHC
