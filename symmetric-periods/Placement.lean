module

public import RootTest

@[expose] public section

namespace SymmetricPeriods
open Finset Polynomial

variable {K I J : Type*} [Field K] [DecidableEq I] [Fintype J]

/-- The input is the set of coordinates carrying a one. Terms can repeat,
    cancel, or have zero coefficient; only the resulting function is symmetric. -/
def Expansion (f : ℕ → K) (c : J → K) (w : J → I → K) : Prop :=
  ∀ B : Finset I, f B.card = ∑ j, c j * ∏ i ∈ B, w j i

private theorem survive (w : J → I → K) (l : List (I × K))
    (fresh : (l.map Prod.fst).Nodup) (f : ℕ → K) (c : J → K) (k : ℕ)
    (rep : ∀ B : Finset I, B ⊆ (l.map Prod.fst).toFinset →
      f (k + B.card) = ∑ j, c j * ∏ i ∈ B, w j i)
    (nz : contract (l.map Prod.snd) f k ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ p ∈ l, w j p.1 ≠ p.2 := by
  induction l generalizing f c with
  | nil =>
    have base : f k = ∑ j, c j := by simpa using rep ∅ (empty_subset _)
    change f k ≠ 0 at nz
    rw [base] at nz
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero nz
    exact ⟨j, hj, by simp⟩
  | cons p l ih =>
    obtain ⟨a, b⟩ := p
    rw [List.map_cons, List.nodup_cons] at fresh
    let d := fun j => c j * (w j a - b)
    have step (B : Finset I) (sub : B ⊆ (l.map Prod.fst).toFinset) :
        diff b f (k + B.card) = ∑ j, d j * ∏ i ∈ B, w j i := by
      have free : a ∉ B := fun h => fresh.1 (List.mem_toFinset.mp (sub h))
      have one := rep (insert a B) (by
        rw [List.map_cons, List.toFinset_cons]; exact insert_subset_insert a sub)
      have zero := rep B (by
        rw [List.map_cons, List.toFinset_cons]; exact sub.trans (subset_insert _ _))
      rw [card_insert_of_notMem free, ← Nat.add_assoc] at one
      rw [diff, one, zero, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [prod_insert free]; unfold d; ring
    obtain ⟨j, hj, rest⟩ := ih fresh.2 (diff b f) d step nz
    obtain ⟨live, miss⟩ := mul_ne_zero_iff.mp hj
    refine ⟨j, live, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · exact sub_ne_zero.mp miss
    · exact rest p h

/-- Every injection of the tests into physical bits leaves a term alive.
    Pin exactly `k` unused bits; there is no exchangeability hypothesis on
    the expansion, and averaging in the coefficient field is unnecessary. -/
theorem covers [Fintype I] {f : ℕ → K} {c : J → K} {w : J → I → K}
    (rep : Expansion f c w) (l : List (I × K)) (fresh : (l.map Prod.fst).Nodup)
    (k : ℕ) (fits : k + l.length ≤ Fintype.card I)
    (nz : contract (l.map Prod.snd) f k ≠ 0) :
    ∃ j, c j ≠ 0 ∧ ∀ p ∈ l, w j p.1 ≠ p.2 := by
  let S := (l.map Prod.fst).toFinset
  have size : S.card = l.length := by
    unfold S
    rw [List.toFinset_card_of_nodup fresh, List.length_map]
  have room : k ≤ (univ \ S).card := by rw [card_sdiff_of_subset (subset_univ S), card_univ, size]; omega
  obtain ⟨A, sub, num⟩ := exists_subset_card_eq room
  have pin (B : Finset I) (inside : B ⊆ S) :
      f (k + B.card) = ∑ j, (c j * ∏ i ∈ A, w j i) * ∏ i ∈ B, w j i := by
    have dis : Disjoint A B := disjoint_left.mpr fun _ x y => (mem_sdiff.mp (sub x)).2 (inside y)
    rw [← num, ← card_union_of_disjoint dis, rep (A ∪ B)]
    simp_rw [prod_union dis, mul_assoc]
  obtain ⟨j, hj, rest⟩ := survive w l fresh f _ k pin nz
  exact ⟨j, (mul_ne_zero_iff.mp hj).1, rest⟩

/-- One common list of root tests works for all assignments to distinct
    sites. The surviving summand may depend on that assignment. -/
theorem root_cover [Fintype I] [DecidableEq K] {f : ℕ → K} {c : J → K} {w : J → I → K}
    {q r h : ℕ} {ζ : K} (root : IsPrimitiveRoot ζ q) (pos : 0 < q)
    (hr : r ≤ h) (fit : q*h ≤ Fintype.card I)
    (rep : Expansion f c w) (test : Detects f (Fintype.card I) q r) :
    ∃ a ∈ nthRootsFinset q (1 : K), ∃ l : List K,
      l.length = q*r + (q-1)*(h-r) ∧ l.length ≤ Fintype.card I ∧
      (∀ b, l.count b = if b ∈ nthRootsFinset q (1 : K) then (if b = a then r else h) else 0) ∧
      ∀ t : List (I × K), t.map Prod.snd = l → (t.map Prod.fst).Nodup →
        ∃ j, c j ≠ 0 ∧ ∀ p ∈ t, w j p.1 ≠ p.2 := by
  obtain ⟨a, ha, l, len, count, i, hi, nz⟩ := root_test root pos hr fit f test
  refine ⟨a, ha, l, len, by omega, count, ?_⟩
  intro t eq fresh
  have size := congrArg List.length eq
  rw [List.length_map] at size
  exact covers rep t fresh i (by omega) (by rwa [eq])

end SymmetricPeriods
