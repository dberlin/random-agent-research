import Mathlib
import Basic
import Numeric
import Split

/-!
# Construction of the search tree

The induction is over the number of cells.  After querying a coordinate `i` and receiving the
answer `β`, the cells requiring the opposite value die; in the surviving cells the coordinate
`i` is erased (set to `none`).  The erased survivors again partition the whole cube, so the
statement being proved by induction is simply the theorem itself for an arbitrary index set.

The generalized statement also tracks a set `V` of coordinates outside which all cells are
free; this gives the depth bound.
-/

namespace SubcubeSearch

open scoped Classical

variable {n : ℕ} {ι : Type}

/-- The surviving cells, with the queried coordinate erased, partition the cube. -/
theorem restrict_partition (c : ι → Term n) (S : Finset ι)
    (hP : ∀ x, ∃! j, j ∈ S ∧ Sat x (c j)) (i : Fin n) (β : Bool) :
    ∀ x, ∃! j, j ∈ S.filter (fun j => c j i ≠ some (!β)) ∧
      Sat x (Function.update (c j) i none) := by
  intro x
  obtain ⟨j, ⟨hjS, hj⟩, huniq⟩ := hP (Function.update x i β)
  refine ⟨j, ⟨?_, ?_⟩, ?_⟩
  · rw [Finset.mem_filter]
    refine ⟨hjS, fun h => ?_⟩
    have h' := hj i _ h
    rw [Function.update_self] at h'
    cases β <;> simp at h'
  · intro i' b hb
    by_cases hi : i' = i
    · rw [hi, Function.update_self] at hb
      cases hb
    · rw [Function.update_of_ne hi] at hb
      have h' := hj i' b hb
      rwa [Function.update_of_ne hi] at h'
  · rintro k ⟨hk, hkx⟩
    rw [Finset.mem_filter] at hk
    apply huniq k ⟨hk.1, ?_⟩
    intro i' b hb
    by_cases hi : i' = i
    · rw [hi] at hb ⊢
      rw [Function.update_self]
      have h2 := hk.2
      rw [hb] at h2
      cases b <;> cases β <;> simp_all
    · rw [Function.update_of_ne hi]
      apply hkx i' b
      rw [Function.update_of_ne hi]
      exact hb

/-- A point of an erased surviving cell with the right answer at the queried coordinate lies in
the original cell. -/
theorem sat_of_restrict {T : Term n} {x : Fin n → Bool} {i : Fin n} {β : Bool}
    (hx : x i = β) (hT : T i ≠ some (!β)) (h : Sat x (Function.update T i none)) : Sat x T := by
  intro i' b hb
  by_cases hi : i' = i
  · rw [hi] at hb ⊢
    rw [hb] at hT
    rw [hx]
    cases b <;> cases β <;> simp_all
  · apply h i' b
    rw [Function.update_of_ne hi]
    exact hb

theorem card_restrict (c : ι → Term n) (S : Finset ι) (i : Fin n) (β : Bool) :
    (S.filter (fun j => c j i ≠ some β)).card = S.card - cnt c S i β := by
  have h : (S.filter (fun j => c j i = some β)).card +
      (S.filter (fun j => c j i ≠ some β)).card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun j => c j i = some β)
  unfold cnt
  omega

/-- The generalized statement proved by strong induction on the number of cells. -/
theorem exists_tree_aux : ∀ (N : ℕ) (c : ι → Term n) (S : Finset ι) (V : Finset (Fin n)),
    S.card = N → (∀ x, ∃! j, j ∈ S ∧ Sat x (c j)) → (∀ j ∈ S, ∀ i ∉ V, c j i = none) →
    ∃ t : DTree n ι, (∀ x, t.eval x ∈ S ∧ Sat x (c (t.eval x))) ∧
      (t.leaves : ℝ) ≤ F S.card ∧ t.depth ≤ V.card ∧ t.depth + 1 ≤ S.card := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c S V hN hP hV
  have hpos : 1 ≤ S.card := by
    obtain ⟨j, ⟨hj, _⟩, _⟩ := hP (fun _ => false)
    exact Finset.card_pos.mpr ⟨j, hj⟩
  rcases Nat.lt_or_ge S.card 2 with h2 | h2
  · -- a single cell: it is the whole cube
    have h1 : S.card = 1 := by omega
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h1
    refine ⟨DTree.leaf j, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨k, ⟨hk, hkx⟩, _⟩ := hP x
      have hkj : k = j := by
        rw [hj] at hk
        exact Finset.mem_singleton.mp hk
      rw [hkj] at hk hkx
      exact ⟨hk, hkx⟩
    · rw [h1, F_one]
      simp [DTree.leaves]
    · simp [DTree.depth]
    · simp only [DTree.depth]
      omega
  · -- at least two cells: split
    have hq0 := qOf_pos h2
    have hq1 := qOf_le_one h2
    obtain ⟨i, hi⟩ := exists_split c S hP h2 (qOf S.card) hq0 hq1 (qOf_pow h2).le
    have ha1 : 1 ≤ cnt c S i false := by
      by_contra h
      have h0 : cnt c S i false = 0 := by omega
      rw [h0, pow_zero] at hi
      have := pow_pos hq0 (cnt c S i true)
      linarith
    have hb1 : 1 ≤ cnt c S i true := by
      by_contra h
      have h0 : cnt c S i true = 0 := by omega
      rw [h0, pow_zero] at hi
      have := pow_pos hq0 (cnt c S i false)
      linarith
    have hab : cnt c S i false + cnt c S i true ≤ S.card := by
      unfold cnt
      rw [← Finset.card_union_of_disjoint]
      · exact Finset.card_le_card
          (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      · rw [Finset.disjoint_filter]
        intro j _ h1 h2
        rw [h1] at h2
        simp at h2
    have hiV : i ∈ V := by
      by_contra hiV
      have hpos' : 0 < (S.filter (fun j => c j i = some false)).card := ha1
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos'
      rw [Finset.mem_filter] at hj
      have h0 := hV j hj.1 i hiV
      rw [h0] at hj
      simp at hj
    have child : ∀ β : Bool, ∃ t : DTree n ι,
        (∀ x, x i = β → t.eval x ∈ S ∧ Sat x (c (t.eval x))) ∧
        (t.leaves : ℝ) ≤ F (S.card - cnt c S i (!β)) ∧ t.depth ≤ V.card - 1 ∧
        t.depth + 1 ≤ S.card - cnt c S i (!β) := by
      intro β
      have hcard := card_restrict c S i (!β)
      have hlt : (S.filter (fun j => c j i ≠ some (!β))).card < N := by
        rw [hcard, ← hN]
        cases β <;> simp only [Bool.not_false, Bool.not_true] <;> omega
      have hV' : ∀ j ∈ S.filter (fun j => c j i ≠ some (!β)), ∀ i' ∉ V.erase i,
          Function.update (c j) i none i' = none := by
        intro j hj i' hi'
        by_cases h : i' = i
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]
          rw [Finset.mem_filter] at hj
          apply hV j hj.1
          intro hV'
          exact hi' (Finset.mem_erase.mpr ⟨h, hV'⟩)
      obtain ⟨t, ht, hl, hd1, hd2⟩ := ih _ hlt (fun j => Function.update (c j) i none)
        (S.filter (fun j => c j i ≠ some (!β))) (V.erase i) rfl
        (restrict_partition c S hP i β) hV'
      refine ⟨t, ?_, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hmem, hsat⟩ := ht x
        rw [Finset.mem_filter] at hmem
        exact ⟨hmem.1, sat_of_restrict hx hmem.2 hsat⟩
      · rw [hcard] at hl
        exact hl
      · rw [Finset.card_erase_of_mem hiV] at hd1
        exact hd1
      · rw [hcard] at hd2
        exact hd2
    obtain ⟨t0, ht0, hl0, hd0, he0⟩ := child false
    obtain ⟨t1, ht1, hl1, hd1, he1⟩ := child true
    simp only [Bool.not_false, Bool.not_true] at hl0 hl1 he0 he1
    refine ⟨DTree.node i t0 t1, ?_, ?_, ?_, ?_⟩
    · intro x
      cases hx : x i with
      | false => simpa [DTree.eval, hx] using ht0 x hx
      | true => simpa [DTree.eval, hx] using ht1 x hx
    · have hsplit := F_split_le h2 (a := cnt c S i false) (b := cnt c S i true)
        (by omega) (by omega) hi
      simp only [DTree.leaves]
      push_cast
      linarith
    · have hVpos : 1 ≤ V.card := Finset.card_pos.mpr ⟨i, hiV⟩
      simp only [DTree.depth]
      omega
    · simp only [DTree.depth]
      omega

end SubcubeSearch
