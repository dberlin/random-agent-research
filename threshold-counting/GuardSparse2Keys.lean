module

public import GcostKeys
public import GuardSparse2Words
public import GuardSparse2

@[expose] public section

/-! Enumerate the pinned words over the ordinary independent signed roster. -/
namespace ThresholdCounting.Gcost
open Counted ProductPanel Guard7 ProjectionGuard ProjectionGuard.GuardPanel
open ProjectionGuard.Sparse2
open scoped Classical
noncomputable section

variable {ι D : Type} [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
    {L E : ι → D → ℚ} {d : ℕ} (H : SparseDiff (realRows L) (realRows E) d)

abbrev Sparse2Key := Σ z : Term (realRows L), (H.pin z.1 → Bool)

/-- Read the selected-row and supplied coordinate masks for this term, even
when another signing has already used the same independent set. Include the
signing visit, projection read/write and the append source visit. -/
def keyBlock (z : Term (realRows L)) : Counted (List (Sparse2Key H)) := do
  tick (Fintype.card ι + Fintype.card D + 2)
  let t ← cwordTable (H.pin z.1) (fun _ => pure ())
  tick (3 * t.length)
  pure (t.map fun p => ⟨z, p.1⟩)

omit [DecidableEq ι] in
private lemma keyBlock_val (z : Term (realRows L)) :
    (keyBlock H z).val = (wordOrder (H.pin z.1)).items.map
      (fun a => (⟨z, a⟩ : Sparse2Key H)) := by
  simp only [keyBlock, bind_val, pure_val, cwordTable_val, List.map_map, Function.comp_def]

/-- `indices` attaches the independence certificates from `cterms` and
materializes its charged Boolean signings. Stream each block into the list. -/
def sparseKeys : Counted (ℕ × List (Sparse2Key H)) := do
  tick (cterms L).cost
  let signed := (indices L).toList
  tick (lengthScan signed.length)
  let keys ← cflatMapM (keyBlock H) signed
  pure (signed.length, keys)

lemma sparseKeys_count : (sparseKeys H).val.1 = Fintype.card (Term (realRows L)) := by
  simp only [sparseKeys, bind_val, pure_val, Finset.length_toList, indices_full, Finset.card_univ]

lemma sparseKeys_all (k : Sparse2Key H) : k ∈ (sparseKeys H).val.2 := by
  obtain ⟨z, a⟩ := k
  simp only [sparseKeys, bind_val, pure_val, cflatMapM_val, List.mem_flatMap, keyBlock_val]
  exact ⟨z, by simp [indices_full], List.mem_map.mpr ⟨a, (wordOrder _).all a, rfl⟩⟩

lemma sparseKeys_nodup : (sparseKeys H).val.2.Nodup := by
  simp only [sparseKeys, bind_val, pure_val, cflatMapM_val, keyBlock_val, List.nodup_flatMap]
  refine ⟨fun z _ => (wordOrder (H.pin z.1)).unique.map ?_, ?_⟩
  · intro a b e
    cases e
    rfl
  · refine (indices L).nodup_toList.pairwise_of_forall_ne fun z _ w _ hzw => ?_
    intro k hk hw
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
    obtain ⟨b, _, e⟩ := List.mem_map.mp hw
    exact hzw (congrArg Sigma.fst e.symm)

def sparseKeyOrder : ProductPanel.Order (Sparse2Key H) :=
  ⟨(sparseKeys H).val.2, sparseKeys_nodup H, sparseKeys_all H⟩

lemma sparseKeys_length : (sparseKeys H).val.2.length =
    ∑ z : Term (realRows L), 2 ^ (H.pin z.1).card := by
  change (sparseKeyOrder H).items.length = _
  rw [Order.length, Fintype.card_sigma]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

omit [DecidableEq ι] in
private lemma keyBlock_bound (z : Term (realRows L)) :
    (keyBlock H z).cost + (keyBlock H z).val.length ≤
      2 ^ (H.pin z.1).card * (Fintype.card ι + Fintype.card D + 3 * (Fintype.card D + 1) * (Fintype.card D + 3) + 7) := by
  have ht := cwordTable_cost (H.pin z.1) (fun _ => pure ()) (C := 0) (fun _ => le_rfl)
  have hr := Nat.le_mul_of_pos_left (Fintype.card ι + Fintype.card D + 2)
    (show 0 < 2 ^ (H.pin z.1).card from by positivity)
  simp only [keyBlock, bind_cost, tick_cost, pure_cost, bind_val, pure_val, List.length_map,
    cwordTable_length, Nat.add_zero]
  exact (Nat.add_le_add (Nat.add_le_add hr (Nat.add_le_add ht le_rfl)) le_rfl).trans_eq
    (by ring)

lemma sparseKeys_cost : (sparseKeys H).cost ≤ (cterms L).cost +
    (lengthScan (Fintype.card (Term (realRows L))) + Fintype.card (Term (realRows L)) *
      2 ^ (d * Module.finrank ℝ (Submodule.span ℝ (Set.range (realRows L)))) *
      (Fintype.card ι + Fintype.card D + 3 * (Fintype.card D + 1) * (Fintype.card D + 3) + 7)) := by
  simp only [sparseKeys, bind_cost, tick_cost, pure_cost, Nat.add_zero]
  rw [Nat.mul_assoc, ← Finset.card_univ, ← indices_full, ← Finset.length_toList]
  refine Nat.add_le_add le_rfl (Nat.add_le_add le_rfl (cflatMapM_cost _ _ fun z _ => (keyBlock_bound H z).trans ?_))
  refine Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
    ((H.pin_card z.1).trans (Nat.mul_le_mul_left _ ?_)))
  have ind : LinearIndependent ℝ (fun i : z.1.val =>
      (⟨realRows L i, Submodule.subset_span (Set.mem_range_self i.val)⟩ :
        Submodule.span ℝ (Set.range (realRows L)))) :=
    z.1.property.codRestrict (Submodule.span ℝ (Set.range (realRows L))) _
  simpa only [Fintype.card_coe] using ind.fintype_card_le_finrank

#print axioms sparseKeys_count
#print axioms sparseKeys_all
#print axioms sparseKeys_nodup
#print axioms sparseKeys_length
#print axioms sparseKeys_cost

end
end ThresholdCounting.Gcost
