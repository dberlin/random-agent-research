module

public import DenseHCRich
public import DenseHCProjection

@[expose] public section

namespace DenseHC.Factor
open Finset
open scoped Classical

variable {V I : Type} [Fintype V] [Fintype I] {K b L : ℕ}

omit [Fintype V] in
private theorem bounded_union (W : I × I → Finset V) (hk : Fintype.card I ≤ K)
    (small : ∀ t, (W t).card ≤ 2 * L) :
    (univ.biUnion W).card ≤ K * K * (2 * L) := by
  calc
    _ ≤ ∑ t, (W t).card := card_biUnion_le
    _ ≤ ∑ _t : I × I, 2 * L := sum_le_sum fun t _ => small t
    _ = Fintype.card I * Fintype.card I * (2 * L) := by simp [Fintype.card_prod]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hk hk)

def maskSlots (K L : ℕ) := K * K * (2 * L) + K * K * (2 * L)

/-- For counting masks it suffices to take a cover for each non-rich type
restricted to large intrinsic cells. This is existential, independent of the
particular greedy packing used to evaluate the decision predicate. -/
theorem exception_cover (p : Labels V I) (G : DGraph V) (hk : Fintype.card I ≤ K) (L : ℕ) :
    ∃ Z : Finset V, Z.card ≤ maskSlots K L ∧ ∀ i j, G i j → i ∉ Z → j ∉ Z →
      Rich G p L (p.row i) (p.col j) := by
  let C := fun t : I × I => univ.filter fun i => p.row i = t.1 ∧ p.col i = t.2
  let small := fun t => if (C t).card ≤ 2 * L then C t else ∅
  have hsmall : ∀ t, (small t).card ≤ 2 * L := by
    intro t
    unfold small
    split
    · assumption
    · simp
  have large : ∀ i ∉ univ.biUnion small, 2 * L < (cell p i).card := by
    intro i hi
    by_contra! h
    apply hi
    refine mem_biUnion.mpr ⟨(p.row i,p.col i),mem_univ _,?_⟩
    have h' : (C (p.row i,p.col i)).card ≤ 2 * L := h
    rw [show small (p.row i,p.col i) = C (p.row i,p.col i) from ite_eq_left h']
    exact mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩
  have covers : ∀ t : I × I, ∃ B : Finset V, B.card ≤ 2 * L ∧
      ∀ x y, G x y → x ∉ B → y ∉ B → p.row x = t.1 → p.col y = t.2 →
      2 * L < (cell p x).card → 2 * L < (cell p y).card → Rich G p L t.1 t.2 := by
    intro t
    by_cases h : Rich G p L t.1 t.2
    · exact ⟨∅, by simp, fun _ _ _ _ _ _ _ _ _ => h⟩
    unfold Rich at h
    rw [not_forall] at h
    obtain ⟨B,hB⟩ := h
    obtain ⟨hb,hn⟩ := not_imp.mp hB
    exact ⟨B,hb,fun x y he hx hy hr hc lx ly =>
      (hn ⟨x,y,he,hx,hy,hr,hc,lx,ly⟩).elim⟩
  choose B hB hb using covers
  refine ⟨univ.biUnion small ∪ univ.biUnion B, (card_union_le _ _).trans
    (Nat.add_le_add (bounded_union small hk hsmall) (bounded_union B hk hB)),?_⟩
  intro i j he hi hj
  apply hb (p.row i,p.col j) i j he _ _ rfl rfl (large i (fun h => hi (mem_union_left _ h)))
    (large j (fun h => hj (mem_union_left _ h)))
  · exact fun h => hi (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,h⟩))
  · exact fun h => hj (mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _,h⟩))

theorem negative_mask [Nontrivial V] {G : DGraph V} {p : Labels V I}
    (legal : Legal false G) (hk : Fintype.card I ≤ K) (hb : Imbalance p b)
    (hbudget : budget K b ≤ L) (hn : L < Fintype.card V) (no : ¬ Hamiltonian (virtual G p)) :
    ∃ Z : Finset V, Z.card ≤ maskSlots K L ∧ ∃ A : I → I → Prop,
      ¬ Hamiltonian (mask G p Z A) ∧ Contains (mask G p Z A) G := by
  obtain ⟨Z,hz,h⟩ := exception_cover p G hk L
  let A : I → I → Prop := fun a b => a = b ∨ Rich G p L a b
  let H := mask G p Z A
  have sub : Contains H G := by
    intro i j he
    refine ⟨fun e => legal.1 j (e ▸ he),?_⟩
    by_cases touch : i ∈ Z ∨ j ∈ Z
    · rw [ite_eq_left touch]; exact he
    · rw [ite_eq_right touch]
      exact Or.inr (h i j he (fun hi => touch (Or.inl hi)) (fun hj => touch (Or.inr hj)))
  refine ⟨Z,hz,A,?_,sub⟩
  intro tour
  have more : ∀ i j, H i j → p.row i ≠ p.col j → ¬ G i j → Rich G p L (p.row i) (p.col j) := by
    intro i j hij ne miss
    have e := hij.2
    by_cases touch : i ∈ Z ∨ j ∈ Z
    · rw [ite_eq_left touch] at e; exact (miss e).elim
    · rw [ite_eq_right touch] at e; exact e.resolve_left ne
  obtain ⟨F,hF⟩ := thin hk hb hbudget hn ((virtual_contains H p).tour tour)
  obtain ⟨Q,hQ⟩ := materialize legal sub more hF
  exact no (virtual_of_wires hQ.actual hQ.forest.toPartial hQ.balance hQ.wired)

end DenseHC.Factor
