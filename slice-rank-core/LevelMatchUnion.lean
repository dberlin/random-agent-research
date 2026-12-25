module

public import LevelMatchPower

@[expose] public section
noncomputable section
namespace SliceCore.LevelMatch
open Finset Classical

private lemma union_bound {α β : Type} [DecidableEq β] (s : Finset α) (f : α → Finset β) (c M : ℕ)
    (h : ∀ x ∈ s, c * #s * #(f x) ≤ M) : c * #(s.biUnion f) ≤ M := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · simp [hs]
  apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr hs)
  rw [← mul_assoc, mul_comm _ c]
  apply le_trans (Nat.mul_le_mul_left _ card_biUnion_le)
  rw [mul_sum]
  exact (sum_le_sum h).trans (by rw [sum_const]; exact le_rfl)

/-- A bounded list works for every source and target at every admissible scale. -/
theorem simultaneous (a b c d : ℕ) (hd : 0 < d) (hc : 0 < c)
    (ha : ∀ m, (a*m).choose m ≤ c^m) :
    ∃ K : ℕ, ∀ n : ℕ, ∃ p : Fin K → Shuffle n,
      ∀ m, 0 < m → m < n → (d+1)*c*(b*m) ≤ d*n →
      ∀ A B : Box n, #A = a*m → #B ≤ b*m →
        ∃ k, #(A.filter fun x => p k x ∈ B) < m := by
  obtain ⟨K,hK⟩ := power_bound a b c d hd hc ha
  refine ⟨K,fun n => ?_⟩
  let I := (range n).filter fun m => 0 < m ∧ (d+1)*c*(b*m) ≤ d*n
  let X (m : ℕ) := (univ : Box n).powersetCard (a*m) ×ˢ (univ : Box n).powersetCard (b*m)
  let fails (m : ℕ) (z : Box n × Box n) :=
    Fintype.piFinset (fun _ : Fin K => blocked z.1 z.2 m)
  let bad (m : ℕ) := (X m).biUnion (fails m)
  let M := Fintype.card (Shuffle n) ^ K
  have bound (m : ℕ) (hm : m ∈ I) : 2*n * #(bad m) ≤ M := by
    obtain ⟨hmn,hpos,hscale⟩ := mem_filter.mp hm
    refine union_bound (X m) (fails m) (2*n) M ?_
    intro z hz
    obtain ⟨hs,ht⟩ := mem_product.mp hz
    have hs' := (mem_powersetCard.mp hs).2
    have ht' := (mem_powersetCard.mp ht).2
    have h := blocked_bound z.1 z.2 m
    rw [hs',ht'] at h
    simp only [X, card_product, card_powersetCard, card_univ, Fintype.card_fin, fails,
      Fintype.card_piFinset_const]
    exact hK hpos (mem_range.mp hmn) hscale h
  have boundAll : 2 * #(I.biUnion bad) ≤ M := by
    refine union_bound I bad 2 M ?_
    intro m hm
    have hi : #I ≤ n := (card_filter_le _ _).trans (card_range _).le
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hi)).trans (bound m hm)
  have hpos : 0 < M := pow_pos Fintype.card_pos _
  have small : #(I.biUnion bad) < #(univ : Finset (Fin K → Shuffle n)) := by
    rw [card_univ, Fintype.card_pi_const]
    change _ < M
    omega
  obtain ⟨p,_,hp⟩ := exists_mem_notMem_of_card_lt_card small
  refine ⟨p, ?_⟩
  intro m hm hmn hscale A B hA hB
  have hb : b*m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hd
    exact (Nat.mul_le_mul_right _ ((Nat.le_succ d).trans (Nat.le_mul_of_pos_right _ hc))).trans hscale
  obtain ⟨T,hBT,_,hT⟩ := exists_subsuperset_card_eq (subset_univ B) hB (by simpa using hb)
  by_contra! h
  apply hp
  refine mem_biUnion.mpr ⟨m,mem_filter.mpr ⟨mem_range.mpr hmn,hm,hscale⟩,?_⟩
  refine mem_biUnion.mpr ⟨(A,T),mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hA⟩,
    mem_powersetCard.mpr ⟨subset_univ _,hT⟩⟩,?_⟩
  apply Fintype.mem_piFinset.mpr
  intro k
  refine mem_filter.mpr ⟨mem_univ _, (h k).trans (card_le_card ?_)⟩
  intro x hx
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,hBT (mem_filter.mp hx).2⟩

#check simultaneous
#print axioms simultaneous
end SliceCore.LevelMatch
