module

public import OrderReversal

@[expose] public section
noncomputable section
namespace Multi.OrderReversal
open Finset Classical

variable {D H X : Type} [Fintype D] [Fintype H] {m n h k r : ℕ}

/-- The guard remains a separate input. There are no don't-care addresses. -/
def address (tag : Fin m ↪ Finset H) (f : Fin m → Table D) : Table (D ⊕ H) :=
  fun b R => ∃ i, (univ.filter fun j : H => Sum.inr j ∈ R) = tag i ∧
    f i b (univ.filter fun x : D => Sum.inl x ∈ R)

theorem section_at (tag : Fin m ↪ Finset H) (f : Fin m → Table D)
    (i : Fin m) (b : Bool) (R : Finset D) :
    address tag f b (R.image Sum.inl ∪ (tag i).image Sum.inr) ↔ f i b R := by
  have data : univ.filter (fun x : D => Sum.inl x ∈
      (R.image Sum.inl ∪ (tag i).image Sum.inr : Finset (D ⊕ H))) = R := by
    ext; simp
  have head : univ.filter (fun j : H => Sum.inr j ∈
      (R.image Sum.inl ∪ (tag i).image Sum.inr : Finset (D ⊕ H))) = tag i := by
    ext; simp
  simp only [address, head, data, tag.injective.eq_iff]
  exact ⟨fun ⟨_, h, u⟩ => h.symm ▸ u, fun u => ⟨i, rfl, u⟩⟩

theorem faithful_address (tag : Fin m ↪ Finset H) :
    Function.Injective (address (D := D) tag) := by
  intro f g he
  funext i b R
  exact propext (by rw [← section_at tag f, ← section_at tag g, he])

/-- The reference order is arbitrary, but fixed before applying the common permutation. -/
abbrev Listings (E : X → Finset (Finset (Fin n))) (m : ℕ) :=
  ∀ x, Fin m ≃ ↥(targets (code n) (aux n) (E x))

theorem listings (E : X → Finset (Finset (Fin n))) (simple : ∀ x, Graph (E x))
    (size : ∀ x, base (E x) = m) : Nonempty (Listings E m) := by
  refine ⟨fun x => (Fintype.equivFinOfCardEq ?_).symm⟩
  rw [Fintype.card_coe, count_targets (code_separates n) (simple x)]
  exact size x

variable {E : X → Finset (Finset (Fin n))}

def selector (tag : Fin m ↪ Finset H) (L : Listings E m) (p : X × Orders m) :=
  address tag fun i => (L p.1 (p.2 i)).val

private theorem sections (L : Listings E m) (p : X × Orders m) :
    univ.image (fun i => (L p.1 (p.2 i)).val) = targets (code n) (aux n) (E p.1) := by
  ext t
  constructor
  · intro ht
    obtain ⟨i, _, rfl⟩ := mem_image.mp ht
    exact (L p.1 (p.2 i)).property
  · intro ht
    exact mem_image.mpr ⟨p.2.symm ((L p.1).symm ⟨t,ht⟩), mem_univ _, by simp⟩

theorem recover_graph (tag : Fin m ↪ Finset H) (L : Listings E m)
    (simple : ∀ x, Graph (E x)) (distinct : Function.Injective E) :
    Function.Injective (selector tag L) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ he
  have eq := faithful_address tag he
  have hxy : x = y := by
    apply distinct
    apply OrderedFamily.targets_injective (code_separates n) (aux n) (simple x) (simple y)
    exact (sections L (x,p)).symm.trans ((congrArg (fun f => univ.image f) eq).trans
      (sections L (y,q)))
  subst y
  have pq : p = q := by
    apply Equiv.ext
    intro i
    exact (L x).injective (Subtype.ext (congrFun eq i))
  rw [pq]

/-- The three finite lower tails for actual Section 2 selectors. Distinctness is
required only for the labelled graphs, not for any circuits or truth tables. -/
theorem selector_tails (tag : Fin m ↪ Finset H)
    {G : Graphs h → Finset (Finset (Fin n))} (L : Listings G m)
    (simple : ∀ x, Graph (G x)) (distinct : Function.Injective G)
    {N : Finset (Finset (Fin n))} (L₀ : Fin m ≃ ↥(targets (code n) (aux n) N))
    (hh : 2^k ≤ h) (hm : 2^k ≤ m) (s₁ s₀ s₂ : ℕ)
    (pairCut : Cut (Fintype.card (CodeBit n ⊕ H) + 1) k (9*h+m) s₁ (r+r))
    (noCut : Cut (Fintype.card (CodeBit n ⊕ H) + 1) k m s₀ r)
    (bestCut : Cut (Fintype.card (CodeBit n ⊕ H) + 1) k (9*h) s₂ r) :
    #{p : Orders m | h.factorial^9 < #{g | Fits {selector tag L (g,p)} s₁} * 2^r} *
      2^r ≤ m.factorial ∧
    #{p : Orders m | Fits {address tag (fun i => (L₀ (p i)).val)} s₀} * 2^r ≤ m.factorial ∧
    #{g | ∃ p, Fits {selector tag L (g,p)} s₂} * 2^r ≤ h.factorial^9 := by
  have inj := recover_graph tag L simple distinct
  refine ⟨typical _ inj hh hm pairCut, fixedNo _ ?_ hm noCut, cheapest _ inj hh bestCut⟩
  intro p q eq
  have same := faithful_address tag eq
  exact Equiv.ext fun i => L₀.injective (Subtype.ext (congrFun same i))

#check selector_tails
#print axioms section_at
#print axioms listings
#print axioms recover_graph
#print axioms selector_tails
end Multi.OrderReversal
