import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Finite parts of the discovery-span and locally certified read-count bounds. -/
namespace ReadSpanBounds
open Finset

variable {J T : Type} [DecidableEq J]

/-- Distinct positive ranks cost at least the triangular number. -/
private theorem triangular (s : Finset J) (d : J → ℕ)
    (pos : ∀ j ∈ s, 0 < d j) (inj : Set.InjOn d ↑s) :
    s.card * (s.card + 1) ≤ 2 * ∑ j ∈ s, d j := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨j, hj, hmax⟩ := exists_max_image s d h
      have hjmax : s.card ≤ d j := by
        have sub : s.image d ⊆ Icc 1 (d j) := by
          intro k hk
          obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
          exact mem_Icc.mpr ⟨pos i hi, hmax i hi⟩
        have bound := card_le_card sub
        rw [card_image_of_injOn inj, Nat.card_Icc] at bound
        omega
      have prev := ih (s.erase j) (erase_ssubset hj)
        (fun i hi => pos i (mem_of_mem_erase hi))
        (fun _ hi _ hk => inj (mem_of_mem_erase hi) (mem_of_mem_erase hk))
      have hc : s.card = (s.erase j).card + 1 := (card_erase_add_one hj).symm
      rw [← sum_erase_add _ d hj, hc, Nat.mul_add 2]
      calc
        _ = (s.erase j).card * ((s.erase j).card + 1) + 2 * ((s.erase j).card + 1) := by ring
        _ ≤ _ := Nat.add_le_add prev (Nat.mul_le_mul_left 2 (hc ▸ hjmax))
    · simp [not_nonempty_iff_eq_empty.mp h]

/-- A position straddling the cut before discovery t+1 has already
been seen by t and is tested again after the new discovery. -/
theorem cut_load (U crossing : Finset J) (first last : J → ℕ) (t : ℕ)
    (sub : crossing ⊆ U) (inj : Set.InjOn first ↑crossing)
    (before : ∀ j ∈ crossing, first j ≤ t) (after : ∀ j ∈ crossing, t < last j) :
    crossing.card * (crossing.card + 1) ≤ 2 * ∑ j ∈ U, (last j - first j) := by
  let d := fun j => t + 1 - first j
  have tri := triangular crossing d (fun j hj => by dsimp [d]; have := before j hj; omega)
    (by
      intro i hi j hj eq
      apply inj hi hj
      have := before i hi
      have := before j hj
      dsimp [d] at eq
      omega)
  apply tri.trans
  apply Nat.mul_le_mul_left
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub
    (f := fun j => last j - first j) (fun _ _ _ => Nat.zero_le _))
  exact sum_le_sum (fun j hj => Nat.sub_le_sub_right (after j hj) _)

/-- The union of the intervals between consecutive occupied segments
charges every incidence after the first to a separating cut. -/
theorem incidence_bound (U : Finset J) (cuts : Finset T) (cross : T → Finset J)
    (uses : J → ℕ) (budget : ℕ)
    (charge : ∀ j ∈ U, uses j ≤ 1 + ∑ t ∈ cuts, if j ∈ cross t then 1 else 0)
    (load : ∀ t ∈ cuts, (cross t).card ≤ budget) :
    ∑ j ∈ U, uses j ≤ U.card + cuts.card * budget := by
  refine (sum_le_sum charge).trans ?_
  rw [sum_add_distrib, sum_comm]
  rw [show (∑ _j ∈ U, (1 : ℕ)) = U.card by simp]
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ _t ∈ cuts, budget := by
      refine sum_le_sum (fun t ht => ?_)
      have sub : U ∩ cross t ⊆ cross t :=
        fun _ hj => (mem_inter.mp hj).2
      simpa using (card_le_card sub).trans (load t ht)
    _ = _ := by simp

/-- Segments are numbered from zero. Charge a repeated position only
at the cut immediately preceding a segment that actually uses it. -/
def returning (U : Finset J) (seg : ℕ → Finset J) (t : ℕ) : Finset J :=
  U.filter fun j => j ∈ seg t ∧ ∃ i ∈ range t, j ∈ seg i

/-- With r cuts, each occupied segment except the earliest is charged
to its own starting cut, including after gaps in the occurrences. -/
theorem occurrence_charge (U : Finset J) (seg : ℕ → Finset J) (r : ℕ)
    (j : J) (hj : j ∈ U) :
    ((range (r + 1)).filter fun i => j ∈ seg i).card ≤
      1 + ∑ t ∈ Icc 1 r, if j ∈ returning U seg t then 1 else 0 := by
  let occ := (range (r + 1)).filter fun i => j ∈ seg i
  by_cases h : occ.Nonempty
  · let a := occ.min' h
    have ha : a ∈ occ := min'_mem _ _
    have sub : occ.erase a ⊆ (Icc 1 r).filter fun t => j ∈ returning U seg t := by
      intro t ht
      obtain ⟨ne, ht⟩ := mem_erase.mp ht
      have le : a ≤ t := min'_le occ t ht
      obtain ⟨hr, hseg⟩ := mem_filter.mp ht
      have hr' := mem_range.mp hr
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
        mem_filter.mpr ⟨hj, hseg, a, mem_range.mpr (by omega), (mem_filter.mp ha).2⟩⟩
    have size := card_le_card sub
    have eq := card_erase_add_one ha
    rw [← sum_filter]
    simp
    change occ.card ≤ _
    omega
  · rw [show ((range (r + 1)).filter fun i => j ∈ seg i) = ∅ from
      not_nonempty_iff_eq_empty.mp h]
    exact Nat.zero_le _

/-- Discovery ranks bound the actual number of distinct segment incidences.
The rank at cut t separates every earlier test from every test in segment t.
Only positions that occur need distinct first ranks. -/
theorem segment_incidence_bound (U : Finset J) (seg : ℕ → Finset J)
    (first last : J → ℕ) (cut : ℕ → ℕ) (r budget : ℕ)
    (inj : Set.InjOn first {j | j ∈ U ∧ ∃ i ≤ r, j ∈ seg i})
    (before : ∀ t ∈ Icc 1 r, ∀ i < t, ∀ j ∈ U, j ∈ seg i → first j ≤ cut t)
    (after : ∀ t ∈ Icc 1 r, ∀ j ∈ U, j ∈ seg t → cut t < last j)
    (span : 2 * ∑ j ∈ U, (last j - first j) ≤ budget * budget) :
    ∑ i ∈ range (r + 1), (U ∩ seg i).card ≤ U.card + r * budget := by
  have load : ∀ t ∈ Icc 1 r, (returning U seg t).card ≤ budget := by
    intro t ht
    have sub : returning U seg t ⊆ U := filter_subset _ _
    have seen : ∀ j ∈ returning U seg t, j ∈ U ∧ ∃ i ≤ r, j ∈ seg i := by
      intro j hj
      exact ⟨sub hj, t, (mem_Icc.mp ht).2, (mem_filter.mp hj).2.1⟩
    have bound := (cut_load U (returning U seg t) first last (cut t) sub
      (fun i hi j hj => inj (seen i hi) (seen j hj))
      (by
        intro j hj
        obtain ⟨i, hi, hseg⟩ := (mem_filter.mp hj).2.2
        exact before t ht i (mem_range.mp hi) j (sub hj) hseg)
      (fun j hj => after t ht j (sub hj) (mem_filter.mp hj).2.1)).trans span
    by_contra! lt
    exact (Nat.not_lt_of_ge bound) (Nat.mul_lt_mul_of_lt_of_lt lt (by omega))
  have total := incidence_bound U (Icc 1 r) (returning U seg)
    (fun j => ((range (r + 1)).filter fun i => j ∈ seg i).card) budget
    (occurrence_charge U seg r) load
  simp only [Nat.card_Icc, Nat.add_sub_cancel] at total
  calc
    _ = ∑ i ∈ range (r + 1), ∑ j ∈ U, if j ∈ seg i then 1 else 0 := by
      apply sum_congr rfl
      intro i _
      simp
    _ ≤ _ := by
      rw [sum_comm]
      simpa [← sum_filter] using total

/-- In a finite experiment, if each ordered control pair survives
at most q times then at most q times the certificate volume many
live positions (counted across all outcomes) meet a live control. -/
theorem collision_bound (U : Finset J) (trials : Finset T) (live : T → Finset J)
    (cert : J → Finset J) (q : ℕ)
    (joint : ∀ j ∈ U, ∀ k ∈ cert j,
      ∑ t ∈ trials, (if j ∈ live t ∧ k ∈ live t then 1 else 0) ≤ q) :
    ∑ t ∈ trials, (U.filter fun j => j ∈ live t ∧ (cert j ∩ live t).Nonempty).card ≤
      (∑ j ∈ U, (cert j).card) * q := by
  classical
  let hit := fun t j k => if j ∈ live t ∧ k ∈ live t then 1 else 0
  calc
    _ ≤ ∑ t ∈ trials, ∑ j ∈ U, ∑ k ∈ cert j, hit t j k := by
      refine sum_le_sum (fun t _ => ?_)
      let bad := U.filter fun j => j ∈ live t ∧ (cert j ∩ live t).Nonempty
      calc
        _ = ∑ _j ∈ bad, (1 : ℕ) := by simp [bad]
        _ ≤ ∑ j ∈ bad, ∑ k ∈ cert j, hit t j k := by
          refine sum_le_sum (fun j h => ?_)
          obtain ⟨hj, k, hk⟩ := (mem_filter.mp h).2
          obtain ⟨hcert, hlive⟩ := mem_inter.mp hk
          have hle := single_le_sum (f := hit t j) (fun _ _ => Nat.zero_le _) hcert
          simpa [hit, hj, hlive] using hle
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := by
      rw [sum_comm, sum_mul]
      refine sum_le_sum (fun j hj => ?_)
      rw [sum_comm]
      simpa [hit] using (sum_le_sum (fun k hk => joint j hj k hk))

omit [DecidableEq J] in
/-- A local witness at the anchor suffices: the varying leg need
not share its certificate or the entire count vector. -/
theorem frozen_certificate {X : Type} (bit : X → J → Bool) (count : X → J → ℕ)
    (x y : X) (j : J) (cert F : Finset J)
    (law : ∀ z, bit z j = bit x j → (∀ k ∈ cert, bit z k = bit x k) → count z j = count x j)
    (same : bit y j = bit x j) (frozen : ∀ k ∉ F, bit y k = bit x k)
    (clean : Disjoint cert F) : count y j = count x j := by
  exact law y same (fun k hk => frozen k (disjoint_left.mp clean hk))

omit [DecidableEq J] in
/-- A certificate for a single opposite-foot position blocks every
new query of that position, without certifying the other counts. -/
theorem certified_no_switch {X : Type} (bit : X → J → Bool)
    (fixed : X → J → ℕ) (varying : X → T → J → ℕ) (segments : Finset T)
    (x y : X) (j : J) (cert F : Finset J)
    (law : ∀ z, bit z j = bit x j → (∀ k ∈ cert, bit z k = bit x k) →
      fixed z j + ∑ i ∈ segments, varying z i j =
      fixed x j + ∑ i ∈ segments, varying x i j)
    (same : bit y j = bit x j) (frozen : ∀ k ∉ F, bit y k = bit x k)
    (clean : Disjoint cert F) (preserved : fixed y j = fixed x j)
    (private_at_anchor : ∀ i ∈ segments, varying x i j = 0) :
    ∀ i ∈ segments, varying y i j = 0 := by
  have eq := frozen_certificate bit
    (fun z k => fixed z k + ∑ i ∈ segments, varying z i k) x y j cert F
    law same frozen clean
  rw [preserved, sum_eq_zero private_at_anchor] at eq
  intro i hi
  have := single_le_sum (f := fun t => varying y t j) (fun _ _ => Nat.zero_le _) hi
  omega

#print axioms cut_load
#print axioms incidence_bound
#print axioms occurrence_charge
#print axioms segment_incidence_bound
#print axioms collision_bound
#print axioms frozen_certificate
#print axioms certified_no_switch
end ReadSpanBounds
