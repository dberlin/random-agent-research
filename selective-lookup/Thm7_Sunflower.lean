module

public import Mathlib

/-!
# Theorem 7: the sunflower lemma of Erdős and Rado

Paper, "Sunflowers at depth four": "more than `l! (r-1)^l` distinct `l`-sets
force an `r`-sunflower. Otherwise a maximal disjoint family has size at most
`r - 1`; one of its at most `l (r - 1)` elements occurs in more than
`(l-1)! (r-1)^(l-1)` sets. Delete it there and induct."

We prove the indexed form used there (repetitions and sets of size at most `l`
allowed, which replaces the padding by private dummies), with the threshold
`l! r^(l+1)`: an indexed family of more than `l! r^(l+1)` sets of size at most
`l` contains `r` indices whose pairwise intersections are all one common core.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset

namespace Thm7

open scoped Classical

variable {ι α : Type*}

/-- Indices with pairwise disjoint sets. -/
def PairDisj (f : ι → Finset α) (D : Finset ι) : Prop :=
  ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Disjoint (f i) (f j)

/-- Indices forming a sunflower with core `K`. -/
def IsSunflower (f : ι → Finset α) (I : Finset ι) (K : Finset α) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≠ j → f i ∩ f j = K

theorem PairDisj.mono {f : ι → Finset α} {D D' : Finset ι} (h : PairDisj f D) (hs : D' ⊆ D) :
    PairDisj f D' := fun i hi j hj hij => h i (hs hi) j (hs hj) hij

theorem isSunflower_of_pairDisj {f : ι → Finset α} {D : Finset ι} (h : PairDisj f D) :
    IsSunflower f D ∅ := fun i hi j hj hij => disjoint_iff_inter_eq_empty.mp (h i hi j hj hij)

/-- A sunflower inside a pairwise disjoint family of at least `r` indices. -/
theorem exists_of_pairDisj {f : ι → Finset α} {s D : Finset ι} (hD : D ⊆ s) (h : PairDisj f D)
    {r : ℕ} (hr : r ≤ D.card) : ∃ I ⊆ s, I.card = r ∧ ∃ K, IsSunflower f I K := by
  obtain ⟨I, hI, hc⟩ := exists_subset_card_eq hr
  exact ⟨I, hI.trans hD, hc, ∅, isSunflower_of_pairDisj (h.mono hI)⟩

theorem card_biUnion_le_mul (f : ι → Finset α) (D : Finset ι) {l : ℕ}
    (hl : ∀ i ∈ D, (f i).card ≤ l) : (D.biUnion f).card ≤ l * D.card := by
  refine card_biUnion_le.trans ?_
  calc ∑ i ∈ D, (f i).card ≤ ∑ _i ∈ D, l := sum_le_sum hl
    _ = l * D.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Double counting of incidences. -/
theorem sum_card_inter (f : ι → Finset α) (S : Finset ι) (U : Finset α) :
    ∑ i ∈ S, (f i ∩ U).card = ∑ x ∈ U, (S.filter fun i => x ∈ f i).card := by
  have h1 (i : ι) : (f i ∩ U).card = ∑ x ∈ U, if x ∈ f i then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext x
    simp [and_comm]
  have h2 (x : α) : (S.filter fun i => x ∈ f i).card = ∑ i ∈ S, if x ∈ f i then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
  simp only [h1, h2]
  exact sum_comm

/-- **The sunflower lemma (Erdős–Rado), indexed form.** -/
theorem sunflower (r : ℕ) :
    ∀ (l : ℕ) (f : ι → Finset α) (s : Finset ι), (∀ i ∈ s, (f i).card ≤ l) →
      l.factorial * r ^ (l + 1) < s.card →
        ∃ I ⊆ s, I.card = r ∧ ∃ K, IsSunflower f I K := by
  rcases Nat.eq_zero_or_pos r with hr0 | hr0
  · intro _ _ s _ _
    exact ⟨∅, empty_subset s, by simp [hr0], ∅, fun i hi => absurd hi (notMem_empty i)⟩
  intro l
  induction l with
  | zero =>
    intro f s hl hs
    have hpd : PairDisj f s := fun i hi j hj _ => by
      have h1 := hl i hi
      have h2 := hl j hj
      rw [Nat.le_zero, card_eq_zero] at h1 h2
      rw [h1]
      exact disjoint_empty_left _
    refine exists_of_pairDisj (subset_refl s) hpd ?_
    simp at hs
    omega
  | succ l ih =>
    intro f s hl hs
    -- a largest pairwise disjoint subfamily
    obtain ⟨D, hDmem, hDmax⟩ := exists_max_image (s.powerset.filter fun D => PairDisj f D) card
      ⟨∅, mem_filter.2 ⟨empty_mem_powerset s, (by intro i hi; simp at hi : PairDisj f ∅)⟩⟩
    obtain ⟨hDs, hDpd⟩ := mem_filter.1 hDmem
    rw [mem_powerset] at hDs
    by_cases hrD : r ≤ D.card
    · exact exists_of_pairDisj hDs hDpd hrD
    push Not at hrD
    set U := D.biUnion f with hU
    have hUcard : U.card ≤ (l + 1) * (r - 1) :=
      (card_biUnion_le_mul f D fun i hi => hl i (hDs hi)).trans
        (Nat.mul_le_mul_left _ (by omega))
    -- every other index meets `U`
    have hmeet : ∀ i ∈ s \ D, 1 ≤ (f i ∩ U).card := by
      intro i hi
      obtain ⟨his, hiD⟩ := mem_sdiff.1 hi
      by_contra hc
      push Not at hc
      have h0 : f i ∩ U = ∅ := card_eq_zero.1 (by omega)
      have hpd' : PairDisj f (insert i D) := by
        intro j hj k hk hjk
        rcases mem_insert.1 hj with rfl | hj' <;> rcases mem_insert.1 hk with rfl | hk'
        · exact absurd rfl hjk
        · rw [disjoint_iff_inter_eq_empty]
          refine eq_empty_of_forall_notMem fun x hx => ?_
          have hx' : x ∈ f j ∩ U :=
            mem_inter.2 ⟨(mem_inter.1 hx).1, mem_biUnion.2 ⟨k, hk', (mem_inter.1 hx).2⟩⟩
          rw [h0] at hx'
          exact notMem_empty x hx'
        · rw [disjoint_iff_inter_eq_empty]
          refine eq_empty_of_forall_notMem fun x hx => ?_
          have hx' : x ∈ f k ∩ U :=
            mem_inter.2 ⟨(mem_inter.1 hx).2, mem_biUnion.2 ⟨j, hj', (mem_inter.1 hx).1⟩⟩
          rw [h0] at hx'
          exact notMem_empty x hx'
        · exact hDpd j hj' k hk' hjk
      have hmem : insert i D ∈ s.powerset.filter fun D => PairDisj f D :=
        mem_filter.2 ⟨mem_powerset.2 (insert_subset his hDs), hpd'⟩
      have := hDmax _ hmem
      rw [card_insert_of_notMem hiD] at this
      omega
    -- a popular element
    set N := l.factorial * r ^ (l + 1) with hN
    have hpop : ∃ x ∈ U, N < ((s \ D).filter fun i => x ∈ f i).card := by
      by_contra hc
      push Not at hc
      have h1 : (s \ D).card ≤ ∑ i ∈ s \ D, (f i ∩ U).card := by
        rw [card_eq_sum_ones]
        exact sum_le_sum hmeet
      rw [sum_card_inter] at h1
      have h2 : ∑ x ∈ U, ((s \ D).filter fun i => x ∈ f i).card ≤ ∑ _x ∈ U, N :=
        sum_le_sum hc
      rw [sum_const, smul_eq_mul] at h2
      have h3 : (s \ D).card + D.card = s.card := card_sdiff_add_card_eq_card hDs
      have h4 : U.card * N ≤ (l + 1) * (r - 1) * N := Nat.mul_le_mul_right _ hUcard
      have h5 : (l + 1).factorial * r ^ (l + 1 + 1) = (l + 1) * N * r := by
        rw [hN, Nat.factorial_succ]
        ring
      have h6 : r ≤ (l + 1) * N := by
        have : r ≤ r ^ (l + 1) := by
          calc r = r ^ 1 := (pow_one r).symm
            _ ≤ r ^ (l + 1) := Nat.pow_le_pow_right hr0 (by omega)
        have hf : 1 ≤ l.factorial := Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero l)
        calc r ≤ r ^ (l + 1) := this
          _ ≤ l.factorial * r ^ (l + 1) := Nat.le_mul_of_pos_left _ hf
          _ ≤ (l + 1) * N := Nat.le_mul_of_pos_left _ (by omega)
      rw [h5] at hs
      -- `(l+1) N r < |s| ≤ (r - 1) + (l+1)(r-1) N`
      have h7 : (l + 1) * (r - 1) * N + (l + 1) * N = (l + 1) * N * r := by
        obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        ring
      omega
    obtain ⟨x, -, hx⟩ := hpop
    set s' := (s \ D).filter fun i => x ∈ f i with hs'
    have hxmem : ∀ i ∈ s', x ∈ f i := fun i hi => (mem_filter.1 hi).2
    have hl' : ∀ i ∈ s', ((f i).erase x).card ≤ l := by
      intro i hi
      rw [card_erase_of_mem (hxmem i hi)]
      have := hl i (mem_sdiff.1 (mem_filter.1 hi).1).1
      omega
    obtain ⟨I, hIs, hIc, K, hK⟩ := ih (fun i => (f i).erase x) s' hl' hx
    refine ⟨I, hIs.trans ((filter_subset _ _).trans sdiff_subset), hIc, insert x K, ?_⟩
    intro i hi j hj hij
    have hfi : f i = insert x ((f i).erase x) := (insert_erase (hxmem i (hIs hi))).symm
    have hfj : f j = insert x ((f j).erase x) := (insert_erase (hxmem j (hIs hj))).symm
    rw [hfi, hfj, ← insert_inter_distrib, hK i hi j hj hij]

end Thm7

end SelectiveLookup
