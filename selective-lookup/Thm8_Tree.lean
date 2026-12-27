module

public import Theorem8Statement

/-!
# Theorem 8: adaptive probe trees

Elementary facts about `ProbeTree`: the read set has at most `depth` elements, and two
inputs agreeing on the read set of one of them follow the same path (same output, same
read set). As an application, the parity-table assertion of Theorem 8.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

namespace ReadPrice

open Finset
open scoped Classical BigOperators

noncomputable section

namespace ProbeTree

variable {P : Type}

theorem probes_card_le (T : ProbeTree P) (v : P → Bool) : (T.probes v).card ≤ T.depth := by
  induction T with
  | out s => simp [probes, depth]
  | probe p next ih =>
    simp only [probes, depth]
    refine (card_insert_le _ _).trans ?_
    have h := ih (v p)
    cases hv : v p <;> rw [hv] at h <;> omega

theorem eval_probes_congr (T : ProbeTree P) (v w : P → Bool)
    (h : ∀ p ∈ T.probes v, w p = v p) : T.eval w = T.eval v ∧ T.probes w = T.probes v := by
  induction T with
  | out s => simp [eval, probes]
  | probe p next ih =>
    simp only [probes, mem_insert] at h
    have hp : w p = v p := h p (Or.inl rfl)
    have := ih (v p) (fun q hq => h q (Or.inr hq))
    simp only [eval, probes, hp]
    exact ⟨this.1, by rw [this.2]⟩

theorem eval_congr (T : ProbeTree P) (v w : P → Bool)
    (h : ∀ p ∈ T.probes v, w p = v p) : T.eval w = T.eval v :=
  (eval_probes_congr T v w h).1

theorem probes_congr (T : ProbeTree P) (v w : P → Bool)
    (h : ∀ p ∈ T.probes v, w p = v p) : T.probes w = T.probes v :=
  (eval_probes_congr T v w h).2

/-- A depth-zero tree is constant. -/
theorem eval_eq_of_depth_eq_zero (T : ProbeTree P) (h : T.depth = 0) (v w : P → Bool) :
    T.eval v = T.eval w := by
  cases T with
  | out s => rfl
  | probe p next => simp [depth] at h

end ProbeTree

/-! ### The parity table -/

private theorem tableSign_not (s : Bool) : tableSign (!s) = -tableSign s := by
  cases s <;> simp [tableSign]

private theorem parityTable_flip {b : ℕ} (z : Word b) (j : Fin b) :
    parityTable b (Function.update z j (!z j)) = !parityTable b z := by
  unfold parityTable
  set S := univ.filter fun k => z k = true
  set S' := univ.filter fun k => Function.update z j (!z j) k = true
  have hrest : S'.erase j = S.erase j := by
    ext k
    by_cases hk : k = j
    · simp [hk]
    · simp [S, S', hk]
  cases hz : z j
  · have hj : j ∉ S := by simp [S, hz]
    have hj' : j ∈ S' := by simp [S', hz]
    have hc : S'.card = S.card + 1 := by
      rw [← card_erase_add_one hj', hrest, erase_eq_of_notMem hj]
    rw [hc]
    by_cases ho : Odd S.card
    · have : ¬ Odd (S.card + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr ho
      simp [ho, this]
    · have : Odd (S.card + 1) := by rw [Nat.odd_add_one]; exact ho
      simp [ho, this]
  · have hj : j ∈ S := by simp [S, hz]
    have hj' : j ∉ S' := by simp [S', hz]
    have hc : S.card = S'.card + 1 := by
      rw [← card_erase_add_one hj, ← hrest, erase_eq_of_notMem hj']
    rw [hc]
    by_cases ho : Odd S'.card
    · have : ¬ Odd (S'.card + 1) := by rw [Nat.odd_add_one]; exact not_not.mpr ho
      simp [ho, this]
    · have : Odd (S'.card + 1) := by rw [Nat.odd_add_one]; exact ho
      simp [ho, this]

/-- Flipping one address bit flips the lookup parity at the parity table. -/
private theorem lookupSign_flip {b B : ℕ} (x : Tuple b B) (i : Fin B) (j : Fin b) :
    lookupSign (parityTable b) (Function.update x i (Function.update (x i) j (!x i j))) =
      -lookupSign (parityTable b) x := by
  unfold lookupSign
  rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ (mem_univ i)]
  have h : ∏ k ∈ univ.erase i,
      tableSign (parityTable b (Function.update x i (Function.update (x i) j (!x i j)) k)) =
      ∏ k ∈ univ.erase i, tableSign (parityTable b (x k)) :=
    prod_congr rfl fun k hk => by rw [Function.update_of_ne (ne_of_mem_erase hk)]
  rw [h, Function.update_self, parityTable_flip, tableSign_not]
  ring

theorem theorem8_parityTable : Theorem8ParityTable := by
  intro b B T hT
  have hall : ∀ (x : Tuple b B) (p : Pos b B), p ∈ T.probes (bits x) := by
    intro x p
    by_contra hp
    obtain ⟨i, j⟩ := p
    set x' := Function.update x i (Function.update (x i) j (!x i j))
    have hagree : ∀ q ∈ T.probes (bits x), bits x' q = bits x q := by
      intro q hq
      have hne : q ≠ (i, j) := fun e => hp (e ▸ hq)
      obtain ⟨i', j'⟩ := q
      simp only [bits, x']
      by_cases hi : i' = i
      · subst hi
        have hj : j' ≠ j := fun e => hne (by rw [e])
        rw [Function.update_self, Function.update_of_ne hj]
      · rw [Function.update_of_ne hi]
    have he := ProbeTree.eval_congr T (bits x) (bits x') hagree
    have h1 := hT x
    have h2 := hT x'
    rw [he, h1, lookupSign_flip] at h2
    have h0 : lookupSign (parityTable b) x ≠ 0 := by
      unfold lookupSign
      exact prod_ne_zero_iff.mpr fun k _ => by cases parityTable b (x k) <;> simp [tableSign]
    exact h0 (by linarith)
  refine ⟨hall, ?_⟩
  have hx : (T.probes (bits (fun _ _ => false : Tuple b B))) = univ :=
    eq_univ_of_forall fun p => hall _ p
  have := ProbeTree.probes_card_le T (bits (fun _ _ => false : Tuple b B))
  rw [hx, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
  exact this

end

end ReadPrice

end SelectiveLookup
