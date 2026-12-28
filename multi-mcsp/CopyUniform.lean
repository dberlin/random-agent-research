module

public import CopyListing
import all PrismWriterSelector
import all ReferenceSelector

@[expose] public section
noncomputable section
namespace Multi.CopyPadded
open Finset Classical OrderReversal Lookup Clone Reference PrismWriter PrismWriter.Selector

attribute [local instance high] Reference.tableEq

/-- A cubic cover cannot use fewer than half of the vertices. -/
theorem cover_half (d : Instance) {C : Finset (Fin d.n)} (h : Cover d.E C) :
    d.n ≤ 2*C.card := by
  have bound : d.E.card ≤ C.card * 3 := calc
    _ ≤ (C.biUnion fun v => d.E.filter fun e => v ∈ e).card := by
      apply card_le_card
      intro e he
      obtain ⟨v,hv,hc⟩ := h e he
      exact mem_biUnion.mpr ⟨v,hc,mem_filter.mpr ⟨he,hv⟩⟩
    _ ≤ ∑ v ∈ C, #{e ∈ d.E | v ∈ e} := card_biUnion_le
    _ = _ := by simp [d.cubic]
  have := degree_count d
  omega

abbrev error (n : ℕ) := 50013 * unitCost (Nat.log 2 n + 1)

/-- The extra scale bit absorbs the dictionary and the four padded copies. -/
theorem error_bound (z : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, let k := Nat.log 2 n + 1;
      4096 ≤ k ∧ 12*Nat.clog 2 k ≤ k ∧ (z+4)*error n ≤ n := by
  obtain ⟨K,hK⟩ := uniform_error (34*(z+4))
  refine ⟨2^K,?_⟩
  intro n hn k
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have lo := Nat.pow_log_le_self 2 hn'.ne'
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have large : K ≤ k := by
    by_contra! h
    exact (hi.trans_le ((Nat.pow_le_pow_right (by decide) h.le).trans hn)).false
  obtain ⟨hk,hj,small⟩ := hK _ large
  refine ⟨hk,hj,?_⟩
  have twice : 2*((z+4)*error n) ≤ 2*n := calc
    _ = (2*50013)*(z+4)*unitCost k := by unfold error k; ring
    _ ≤ (34*(z+4)+4)*3102*unitCost k := Nat.mul_le_mul_right _ (by omega)
    _ = (34*(z+4)+4)*(3102*unitCost k) := Nat.mul_assoc ..
    _ ≤ 2^k := small
    _ ≤ 2*n := by unfold k; rw [pow_succ]; omega
  omega

private theorem prices (d : Instance) {k : ℕ} (hk : 4096 ≤ k)
    (hj : 12*Nat.clog 2 k ≤ k) (hi : d.n ≤ 2^k) :
    let m := size d.E
    let T := columnsOf d.E
    let l := ordered Fin.val d.E
    (∃ x y : Fin l.length → Fin d.n, Monotone x ∧ (∀ j, l.get j = {x j,y j}) ∧
      (∀ j, x j < y j) ∧ ∃ L : Fin m ≃ T, List.ofFn (fun i => (L i).val) = listing x y ∧
        Fits {address (binaryTag m) (fun i => (L i).val)} (3*d.n/2+50013*unitCost k)) ∧
    ∀ L : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L i).val)}
      (m+3*d.n/2+50013*unitCost k) := by
  intro m T l
  have hn := d.pos
  have hd := degree_count d
  have ha := (aux_spec (show 2 ≤ 4*d.n by omega)).2
  have hm : m ≤ 4096*2^k := by unfold m size; omega
  have lim : Limits k m (4*d.n) := ⟨hk,hj,hm,by omega,by omega⟩
  obtain ⟨x,y,hx,ends,lt,L,hL⟩ := sorted_listing d
  have len : l.length = d.E.card := ordered_length ..
  have hb : 4*block l.length ≤ 4096*2^k := by
    have le : Nat.clog 2 l.length ≤ k+1 := Nat.clog_le_of_le_pow (by rw [pow_succ]; omega)
    have p := Nat.pow_le_pow_right (by decide : 0 < 2) le
    rw [pow_succ] at p
    unfold block; omega
  let A := DictionaryOrder.words (4*d.n)
  have lenA : (A.map mono).length = (aux (4*d.n)).card := by
    rw [List.length_map, ← List.toFinset_card_of_nodup (DictionaryOrder.words_nodup _)]
    exact congrArg Finset.card (DictionaryOrder.words_set _)
  have dict := DictionaryOrder.cost lim (by unfold m size; omega : 0 + (aux (4*d.n)).card ≤ m)
  have pair := edges hk hj hm hn (show d.n ≤ l.length by omega) hb
    (show 0 + (A.map mono).length + 4*l.length ≤ m by unfold m size; omega) x y hx
  have ref := segment_address hL (segment_append dict pair)
  have u : 2 ≤ unitCost k := by
    have := smallCost hk hj
    have h : 0 < k^2 := pow_pos (by omega) _
    omega
  refine ⟨⟨x,y,hx,ends,lt,L,hL,?_⟩,fun L' => ?_⟩
  · obtain ⟨p,hp,np,all⟩ := ref
    exact ⟨p,hp,by change _ ≤ 50000*unitCost k + (l.length + 11*unitCost k) + 1 at np; omega,all⟩
  · obtain ⟨p,hp,np,all⟩ := permuted hk hj hm L ref L'
    refine ⟨p,hp,?_,all⟩
    change _ ≤ 50000*unitCost k + (l.length + 11*unitCost k) + 1 + (m+unitCost k) + 1 at np
    omega

/-- Theorem 6. A single cutoff works for every graph and every shortest-address
ordering. The joint identity applies to all budgets, including those below half. -/
theorem four_copy_selector (z : ℕ) :
    ∃ n₀ : ℕ, ∀ d : Instance, n₀ ≤ d.n →
      let m := size d.E
      let T := columnsOf d.E
      let l := ordered Fin.val d.E
      let r := error d.n
      (z+4)*r ≤ d.n ∧ T.card = m ∧
      (∀ s, Fits T s ↔ m + 4*OrderReversal.coverPrice d.E d.simple ≤ s) ∧
      (∀ b, Fits T (m+4*b) ↔ ∃ C, Cover d.E C ∧ C.card ≤ b) ∧
      (∀ b, Fits T (m+4*b) → d.n ≤ 2*b) ∧
      (∃ x y : Fin l.length → Fin d.n, Monotone x ∧ (∀ j, l.get j = {x j,y j}) ∧
        (∀ j, x j < y j) ∧ ∃ L : Fin m ≃ T, List.ofFn (fun i => (L i).val) = listing x y ∧
          Fits {address (binaryTag m) (fun i => (L i).val)} (3*d.n/2+r)) ∧
      (∀ L : Fin m ≃ T, Fits {address (binaryTag m) (fun i => (L i).val)} (m+3*d.n/2+r)) ∧
      (∀ b, d.n ≤ 2*b → m+3*d.n/2+r+(d.n/2-r) ≤ m+4*b) := by
  obtain ⟨n₀,h⟩ := error_bound z
  refine ⟨n₀,?_⟩
  intro d hd m T l r
  obtain ⟨hk,hj,small⟩ := h d.n hd
  have big : 2 ≤ 4*d.n := by have := d.pos; omega
  have card : T.card = m := fourCopies_columns (numbering d.n) d.simple
  have test (b : ℕ) : Fits T (m+4*b) ↔ ∃ C, Cover d.E C ∧ C.card ≤ b := by
    rw [← card]
    exact fourCopies_budget big (numbering d.n) d.simple b
  obtain ⟨ref,all⟩ := prices d hk hj (Nat.lt_pow_succ_log_self (by decide : 1 < 2) d.n).le
  refine ⟨small,card,fourCopies_joint big (numbering d.n) d.simple,test,?_,ref,all,?_⟩
  · intro b hb
    obtain ⟨C,hC,hb'⟩ := (test b).mp hb
    have := cover_half d hC
    omega
  · intro b hb
    have le : 4*r ≤ d.n := (Nat.mul_le_mul_right r (Nat.le_add_left _ _)).trans small
    omega

#print axioms cover_half
#print axioms error_bound
#print axioms four_copy_selector
end Multi.CopyPadded
end
