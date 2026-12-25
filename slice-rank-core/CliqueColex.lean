module

public import Mathlib.Combinatorics.SetFamily.KruskalKatona
public import Mathlib.Combinatorics.SetFamily.LYM

@[expose] public section
noncomputable section
namespace SliceCore.Block.JointKernel.Clique
open Finset Finset.Colex
open scoped FinsetFamily

abbrev Family := Finset (Finset ℕ)
variable {A B : Family} {t r n : ℕ}

theorem nested (a : IsInitSeg A t) (b : IsInitSeg B t) (h : #A ≤ #B) : A ⊆ B := by
  rcases a.total b with h' | h'
  · exact h'
  · exact (eq_of_subset_of_card_le h' h).symm.subset

theorem full (n t : ℕ) : IsInitSeg ((range n).powersetCard t) t := by
  refine ⟨fun _ hs => (mem_powersetCard.mp hs).2, ?_⟩
  intro s u hs h
  exact mem_powersetCard.mpr ⟨fun _ ha => mem_range.mpr (forall_lt_mono h.1.le
    (fun _ hb => mem_range.mp ((mem_powersetCard.mp hs).1 hb)) _ ha), h.2⟩

theorem exists_first (ht : 0 < t) (r : ℕ) : ∃ A : Family, IsInitSeg A t ∧ #A = r := by
  induction r with
  | zero => exact ⟨∅, isInitSeg_empty, card_empty⟩
  | succ r ih =>
    obtain ⟨A, a, ha⟩ := ih
    let U := (range (t+r)).powersetCard t
    have h : #A < #U := by
      rw [ha, show #U = (t+r).choose t by simp [U]]
      clear ha a A U
      induction r with
      | zero => simp
      | succ r ih =>
        obtain _ | t := t
        · omega
        rw [← Nat.add_assoc, Nat.choose_succ_succ]
        have := Nat.choose_pos (show t ≤ t+1+r by omega)
        change r+1 < (t+1+r).choose t + (t+1+r).choose (t+1)
        omega
    obtain ⟨s, hs, hn⟩ := exists_mem_notMem_of_card_lt_card h
    obtain ⟨s, hs, hm⟩ := exists_min_image (U \ A) toColex ⟨s, mem_sdiff.mpr ⟨hs, hn⟩⟩
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hs
    refine ⟨insert s A, ⟨?_, ?_⟩, by rw [card_insert_of_notMem hn, ha]⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact (full _ _).1 hs
      · exact a.1 hx
    intro x y hx hy
    apply mem_insert_of_mem
    rcases mem_insert.mp hx with rfl | hx
    · by_contra h'
      exact hy.1.not_ge (hm y (mem_sdiff.mpr ⟨(full _ _).2 hs hy, h'⟩))
    exact a.2 hx hy

/-- The first `r` sets at level `t` on the natural numbers. -/
def first (t r : ℕ) : Family :=
  if ht : 0 < t then (exists_first ht r).choose else ∅

theorem first_spec (ht : 0 < t) (r : ℕ) :
    IsInitSeg (first t r) t ∧ #(first t r) = r := by
  rw [first, dite_eq_left ht]
  exact (exists_first ht r).choose_spec

theorem lift_family (h : ∀ s ∈ A, s ⊆ range n) :
    ∃ D : Finset (Finset (Fin n)), D.image (image Fin.val) = A := by
  have h' : A ⊆ (univ : Finset (Finset (Fin n))).image (image Fin.val) := by
    intro s hs
    have sub : s ⊆ (univ : Finset (Fin n)).image Fin.val := fun i hi =>
      mem_image.mpr ⟨⟨i, mem_range.mp (h s hs hi)⟩, mem_univ _, rfl⟩
    obtain ⟨u, _, hu⟩ := subset_image_iff.mp sub
    exact mem_image.mpr ⟨u, mem_univ _, hu⟩
  obtain ⟨D, _, hd⟩ := subset_image_iff.mp h'
  exact ⟨D, hd⟩

theorem shadow_val (D : Finset (Finset (Fin n))) :
    ∂ (D.image (image Fin.val)) = (∂ D).image (image Fin.val) := by
  ext x
  constructor
  · intro h
    obtain ⟨s, hs, i, hi, rfl⟩ := mem_shadow_iff.mp h
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hs
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_image.mpr ⟨_, erase_mem_shadow hu hj, image_erase Fin.val_injective _ _⟩
  · intro h
    obtain ⟨s, hs, rfl⟩ := mem_image.mp h
    obtain ⟨u, hu, i, hi, rfl⟩ := mem_shadow_iff.mp hs
    rw [image_erase Fin.val_injective]
    exact erase_mem_shadow (mem_image_of_mem _ hu) (mem_image_of_mem _ hi)

theorem sized_val {D : Finset (Finset (Fin n))}
    (a : Set.Sized t (D.image (image Fin.val) : Set (Finset ℕ))) :
    Set.Sized t (D : Set (Finset (Fin n))) := by
  intro x hx
  simpa only [card_image_of_injective _ Fin.val_injective] using a (mem_image_of_mem _ hx)

private theorem init_val {D : Finset (Finset (Fin n))}
    (a : IsInitSeg (D.image (image Fin.val)) t) : IsInitSeg D t := by
  refine ⟨sized_val a.1, ?_⟩
  intro x y hx hy
  have sm : StrictMono (@Fin.val n) := fun _ _ h => h
  have mem := a.2 (mem_image_of_mem _ hx) ⟨(toColex_image_lt_toColex_image sm).mpr hy.1,
    (card_image_of_injective _ sm.injective).trans hy.2⟩
  obtain ⟨u, hu, eu⟩ := mem_image.mp mem
  exact image_injective sm.injective eu ▸ hu

/-- Kruskal–Katona without a fixed ambient alphabet. -/
theorem shadow_min (a : Set.Sized t (A : Set (Finset ℕ))) (b : IsInitSeg B t) (h : #B ≤ #A) :
    #(∂ B) ≤ #(∂ A) := by
  obtain ⟨n, hn⟩ := ((A ∪ B).biUnion id).exists_nat_subset_range
  obtain ⟨D, rfl⟩ := lift_family (A := A) (n := n) fun _ hs =>
    (subset_biUnion_of_mem id (mem_union_left B hs)).trans hn
  obtain ⟨E, rfl⟩ := lift_family (A := B) (n := n) fun _ hs =>
    (subset_biUnion_of_mem id (mem_union_right _ hs)).trans hn
  simp only [shadow_val, card_image_of_injective _ (image_injective Fin.val_injective)] at h ⊢
  exact kruskal_katona (sized_val a) h (init_val b)

theorem initial_shadow (a : IsInitSeg A (t+1)) : IsInitSeg (∂ A) t := by
  obtain ⟨n, hn⟩ := (A.biUnion id).exists_nat_subset_range
  obtain ⟨D, rfl⟩ := lift_family (A := A) (n := n) fun _ hs =>
    (subset_biUnion_of_mem id hs).trans hn
  refine ⟨a.1.shadow, ?_⟩
  rw [shadow_val]
  intro x y hx hy
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
  have sub : y ⊆ (univ : Finset (Fin n)).image Fin.val := by
    intro i hi
    have h : i < n := forall_lt_mono hy.1.le (by
      intro j hj
      obtain ⟨j, _, rfl⟩ := mem_image.mp hj
      exact j.isLt) i hi
    exact mem_image.mpr ⟨⟨i,h⟩, mem_univ _, rfl⟩
  obtain ⟨y, _, rfl⟩ := subset_image_iff.mp sub
  have sm : StrictMono (@Fin.val n) := fun _ _ h => h
  exact mem_image_of_mem _ ((init_val a).shadow.2 hu
    ⟨(toColex_image_lt_toColex_image sm).mp hy.1,
      (card_image_of_injective _ sm.injective).symm.trans hy.2⟩)

/-- All supported `(t+1)`-cliques. -/
def cliques (t : ℕ) (A : Family) : Family :=
  ((A.biUnion id).powersetCard (t+1)).filter fun s => ∀ i ∈ s, s.erase i ∈ A

theorem mem_cliques (ht : 0 < t) {s : Finset ℕ} :
    s ∈ cliques t A ↔ #s = t+1 ∧ ∀ i ∈ s, s.erase i ∈ A := by
  simp only [cliques, mem_filter, mem_powersetCard]
  refine ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨?_, h.1⟩,h.2⟩⟩
  intro i hi
  have h' : 0 < #(s.erase i) := by rw [card_erase_of_mem hi, h.1]; omega
  obtain ⟨j,hj⟩ := card_pos.mp h'
  exact subset_biUnion_of_mem id (h.2 j (mem_erase.mp hj).2)
    (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm,hi⟩)

theorem initial_cliques (ht : 0 < t) (a : IsInitSeg A t) :
    IsInitSeg (cliques t A) (t+1) := by
  refine ⟨fun _ hs => ((mem_cliques ht).mp hs).1, ?_⟩
  intro s u hs h
  obtain ⟨cs, faces⟩ := (mem_cliques ht).mp hs
  refine (mem_cliques ht).mpr ⟨h.2, fun i hi => ?_⟩
  have le := erase_le_erase_min' h.1.le (h.2.trans cs.symm).le hi
  rcases le.eq_or_lt with e | l
  · rw [toColex_inj.mp e]
    exact faces _ (min'_mem _ _)
  exact a.2 (faces _ (min'_mem _ _)) ⟨l, by rw [card_erase_of_mem hi, h.2]; rfl⟩

def count (t r : ℕ) : ℕ := #(cliques t (first t r))

theorem shadow_subset (ht : 0 < t) : ∂ (cliques t A) ⊆ A := by
  intro x hx
  obtain ⟨s, hs, i, hi, rfl⟩ := mem_shadow_iff.mp hx
  exact ((mem_cliques ht).mp hs).2 i hi

/-- Sharp inverse shadow bound, attained by the cliques of the initial segment. -/
theorem inverse_shadow (ht : 0 < t) (a : Set.Sized (t+1) (A : Set (Finset ℕ))) (h : #(∂ A) ≤ r) :
    #A ≤ count t r := by
  obtain ⟨b,hb⟩ := first_spec (show 0 < t+1 by omega) #A
  obtain ⟨c,hc⟩ := first_spec ht r
  have sub := nested (initial_shadow b) c ((shadow_min a b hb.le).trans (h.trans hc.ge))
  rw [← hb]
  apply card_le_card
  exact fun _ hs => (mem_cliques ht).mpr ⟨b.1 hs, fun _ hi => sub (erase_mem_shadow hs hi)⟩

theorem clique_bound (ht : 0 < t) (h : #A ≤ r) : #(cliques t A) ≤ count t r :=
  inverse_shadow ht (fun _ hs => ((mem_cliques ht).mp hs).1)
    ((card_le_card (shadow_subset ht)).trans h)

#check nested
#print axioms nested
#check full
#print axioms full
#check exists_first
#print axioms exists_first
#check first_spec
#print axioms first_spec
#check lift_family
#print axioms lift_family
#check shadow_val
#print axioms shadow_val
#check sized_val
#print axioms sized_val
#check shadow_min
#print axioms shadow_min
#check initial_shadow
#print axioms initial_shadow
#check mem_cliques
#print axioms mem_cliques
#check initial_cliques
#print axioms initial_cliques
#check shadow_subset
#print axioms shadow_subset
#check inverse_shadow
#print axioms inverse_shadow
#check clique_bound
#print axioms clique_bound
end SliceCore.Block.JointKernel.Clique
