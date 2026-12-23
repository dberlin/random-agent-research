import Promise

/-! Balanced packings, including repeated empty petals. -/
namespace IntersectionProtocol
open Finset
variable {α : Type*} [DecidableEq α]
variable {P : Finset (Finset α)} {col : Finset α → Bool} {T : Finset α}
    {b : ℕ} {l : List (Finset α)}

/-- Index the witness by a colour and an index within that colour. -/
theorem IsWitness.array (h : IsWitness P col T b l) :
    ∃ A : Bool × Fin b → Finset α,
      (∀ i, A i ∈ P ∧ T ⊆ A i ∧ col (A i) = i.1) ∧
      ∀ i j, i ≠ j → Disjoint (A i \ T) (A j \ T) := by
  have len := congrArg List.length h.2.1
  simp only [List.length_map, List.length_append, List.length_replicate] at len
  let pos := fun i : Bool × Fin b => if i.1 then b+i.2.val else i.2.val
  have lt (i) : pos i < l.length := by unfold pos; split <;> omega
  have inj : Function.Injective pos := by
    rintro ⟨c, i⟩ ⟨d, j⟩ hij
    cases c <;> cases d <;> simp [pos] at hij ⊢ <;> omega
  refine ⟨fun i => l[pos i]'(lt i), ?_, ?_⟩
  · intro i
    have hm := h.1 _ (List.getElem_mem (lt i))
    refine ⟨hm.1, hm.2, ?_⟩
    have hl : pos i < (l.map col).length := by simpa using lt i
    change col (l[pos i]'(lt i)) = i.1
    rw [← List.getElem_map (h := hl)]
    simp only [h.2.1]
    cases hi : i.1
    · rw [List.getElem_append_left (by simp [pos, hi]), List.getElem_replicate]
    · rw [List.getElem_append_right (by simp [pos, hi]), List.getElem_replicate]
  · intro i j hij
    have pw := List.pairwise_iff_getElem.mp h.2.2
    rcases lt_or_gt_of_ne (inj.ne hij) with hlt | hgt
    · exact pw _ _ (lt i) (lt j) hlt
    · exact (pw _ _ (lt j) (lt i) hgt).symm

/-- The colour opposite the core cannot repeat. -/
theorem IsWitness.bound (h : IsWitness P col T b l) : b ≤ P.card := by
  obtain ⟨A, ha, hd⟩ := h.array
  let f := fun i : Fin b => A (!col T, i)
  have inj : Function.Injective f := by
    intro i j he
    by_contra hn
    have dis : Disjoint (f i \ T) (f j \ T) := hd _ _ (by simp [hn])
    rw [← he, disjoint_self] at dis
    have sub : f i ⊆ T := sdiff_eq_empty_iff_subset.mp dis
    have eq := Subset.antisymm sub (ha _).2.1
    have hc : col (f i) = !col T := (ha _).2.2
    rw [eq] at hc
    cases ht : col T <;> simp [ht] at hc
  simpa using (card_le_card_of_injOn (s := univ) (t := P) f (fun i _ => (ha _).1) inj.injOn)

/-- `allowed` permits the additional two size constraints on equal layers. -/
noncomputable def packingWith (P : Finset (Finset α)) (col : Finset α → Bool)
    (allowed : Finset α → List (Finset α) → Prop) : ℕ := by
  classical
  exact Nat.findGreatest (fun b => ∃ T l, IsWitness P col T b l ∧ allowed T l) P.card

theorem packingWith_max (allowed : Finset α → List (Finset α) → Prop)
    (h : IsWitness P col T b l) (ok : allowed T l) : b ≤ packingWith P col allowed := by
  classical
  exact Nat.le_findGreatest h.bound ⟨T, l, h, ok⟩

noncomputable def packing (P : Finset (Finset α)) (col : Finset α → Bool) :=
  packingWith P col (fun _ _ => True)

theorem packing_attained (P : Finset (Finset α)) (col : Finset α → Bool) :
    ∃ T l, IsWitness P col T (packing P col) l := by
  classical
  have h : IsWitness P col ∅ 0 [] := by simp [IsWitness]
  obtain ⟨T, l, hl, _⟩ := Nat.findGreatest_spec
    (P := fun b => ∃ T l, IsWitness P col T b l ∧ True) h.bound ⟨∅, [], h, trivial⟩
  exact ⟨T, l, hl⟩

theorem packing_no (P : Finset (Finset α)) (col : Finset α → Bool) (T l) :
    ¬IsWitness P col T (packing P col + 1) l := fun h =>
  Nat.not_succ_le_self _ (packingWith_max (fun _ _ => True) h trivial)

/-- Lemma 11. No injectivity of the encoded inputs is required. -/
theorem IsWitness.embed (h : IsWitness P col T b l) :
    ∃ X : Finset (Bool × Fin b) → Finset α, ∀ u v i, u ∩ v = {i} →
      X u ∩ X v ∈ P ∧ col (X u ∩ X v) = i.1 := by
  obtain ⟨A, ha, hd⟩ := h.array
  let X := fun u : Finset (Bool × Fin b) => T ∪ u.biUnion A
  refine ⟨X, fun u v i he => ?_⟩
  have eq : X u ∩ X v = A i := by
    have hi : i ∈ u ∩ v := he.symm ▸ mem_singleton_self _
    ext e
    simp only [X, mem_inter, mem_union, mem_biUnion]
    constructor
    · rintro ⟨ht | ⟨j, hj, he₁⟩, hv⟩
      · exact (ha i).2.1 ht
      by_cases ht : e ∈ T
      · exact (ha i).2.1 ht
      obtain ⟨k, hk, he₂⟩ := hv.resolve_left ht
      have hjk : j = k := by
        by_contra hn
        exact disjoint_left.mp (hd j k hn) (mem_sdiff.mpr ⟨he₁, ht⟩) (mem_sdiff.mpr ⟨he₂, ht⟩)
      subst k
      have hji : j = i := mem_singleton.mp (he ▸ mem_inter.mpr ⟨hj, hk⟩ : j ∈ ({i} : Finset _))
      exact hji ▸ he₁
    · intro h'
      exact ⟨.inr ⟨i, (mem_inter.mp hi).1, h'⟩, .inr ⟨i, (mem_inter.mp hi).2, h'⟩⟩
  rw [eq]
  exact ⟨(ha i).1, (ha i).2.2⟩
end IntersectionProtocol
