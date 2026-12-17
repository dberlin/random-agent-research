import EntropyData

namespace GrowingBudget.Partition
open Finset
variable {r : ℕ}

def nodes : Partition r → Finset (Finset (Fin r))
  | single i => {{i}}
  | join l u => insert (l.leaves ∪ u.leaves) (l.nodes ∪ u.nodes)

theorem root_mem (p : Partition r) : p.leaves ∈ p.nodes := by
  cases p <;> simp [nodes, leaves]

theorem nodes_nonempty (p : Partition r) : p.nodes.Nonempty := ⟨_, p.root_mem⟩

theorem node_bound (p : Partition r) {s : ℕ} (hf : p.Full s) :
    p.nodes.card + 1 ≤ 2*p.leaves.card := by
  induction p generalizing s with
  | single i => simp [leaves, nodes]
  | join l u il iu =>
    cases s with
    | zero => exact False.elim hf
    | succ s =>
      obtain ⟨hl, hu, hdis⟩ := hf
      rw [nodes, leaves, card_union_of_disjoint hdis]
      have := card_insert_le (l.leaves ∪ u.leaves) (l.nodes ∪ u.nodes)
      have := card_union_le l.nodes u.nodes
      have := il hl
      have := iu hu
      omega

theorem nodes_card (p : Partition r) {s : ℕ} (hf : p.Full s) : p.nodes.card ≤ 2*r := by
  have h := card_le_univ p.leaves
  rw [Fintype.card_fin] at h
  have := p.node_bound hf
  omega

private theorem build (s : ℕ) (F : Finset (Fin r)) (h : F.card = 2^s) :
    ∃ p : Partition r, p.Full s ∧ p.leaves = F := by
  induction s generalizing F with
  | zero =>
    obtain ⟨i, rfl⟩ := card_eq_one.mp (show F.card = 1 from h)
    exact ⟨.single i, rfl, rfl⟩
  | succ s ih =>
    rw [pow_succ] at h
    obtain ⟨A, ha, hA⟩ := exists_subset_card_eq (show 2^s ≤ F.card by omega)
    obtain ⟨l, hl, el⟩ := ih A hA
    obtain ⟨u, hu, eu⟩ := ih (F \ A) (by rw [card_sdiff_of_subset ha]; omega)
    refine ⟨.join l u, ⟨hl,hu,?_⟩, ?_⟩
    · rw [el,eu]; exact disjoint_sdiff_self_right
    · rw [leaves,el,eu]; exact union_sdiff_of_subset ha

theorem exists_full (s : ℕ) : ∃ p : Partition (2^s), p.Full s ∧ p.leaves = univ :=
  build s univ (by simp)

theorem balanced (K : ℝ) : ∃ p : Partition (segments K), p.Full (depth K) ∧
    p.leaves = univ ∧ p.nodes.Nonempty ∧ p.leaves ∈ p.nodes ∧ p.nodes.card ≤ 2*segments K := by
  obtain ⟨p,hf,hr⟩ := exists_full (depth K)
  exact ⟨p,hf,hr,p.nodes_nonempty,p.root_mem,p.nodes_card hf⟩

#print axioms balanced
end GrowingBudget.Partition
