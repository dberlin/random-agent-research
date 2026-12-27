module

public import Thm7_Short
public import Thm7_Depth4F

/-! # Outgoing bands for bounded-reach depth five -/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7.Interpolation

open Finset Filter
open scoped Classical BigOperators

noncomputable section

universe uG

variable {b B r n : ℕ}

variable (C : Circuit b B 5)

def bandAt (l lo hi : ℕ) : ℕ :=
  ∑ g ∈ (range (C.width l)).filter (fun g => lo ≤ degTo C l g ∧ degTo C l g < hi), degTo C l g

def band (lo hi : ℕ) := bandAt C 1 lo hi + bandAt C 2 lo hi

theorem sum_bandAt_le (l : ℕ) (S : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ S, ∀ s' ∈ S, s < s' → hi s ≤ lo s') :
    ∑ s ∈ S, bandAt C l (lo s) (hi s) ≤ C.outWires l := by
  unfold bandAt
  rw [← Finset.sum_biUnion]
  · exact Wires5.sum_degTo_le C l _
  · intro s hs s' hs' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg hg'
    have a := (Finset.mem_filter.1 hg).2
    have a' := (Finset.mem_filter.1 hg').2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h s hs s' hs' hlt; omega
    · have := h s' hs' s hs hlt; omega

theorem sum_band_le (S : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ S, ∀ s' ∈ S, s < s' → hi s ≤ lo s') :
    ∑ s ∈ S, band C (lo s) (hi s) ≤ C.wires := by
  unfold band
  rw [sum_add_distrib]
  exact (Nat.add_le_add (sum_bandAt_le C 1 S lo hi h) (sum_bandAt_le C 2 S lo hi h)).trans
    (by have := Wires5.outWires_add C; omega)

theorem exists_band (S : ℕ) (hS : 0 < S) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ range S, ∀ s' ∈ range S, s < s' → hi s ≤ lo s') :
    ∃ s ∈ range S, band C (lo s) (hi s) * S ≤ C.wires := by
  by_contra hcon
  push Not at hcon
  have h1 := sum_band_le C (range S) lo hi h
  have h2 : ∑ _s ∈ range S, C.wires < ∑ s ∈ range S, band C (lo s) (hi s) * S :=
    Finset.sum_lt_sum_of_nonempty ⟨0, by simp [hS]⟩ hcon
  rw [sum_const, card_range, smul_eq_mul, ← Finset.sum_mul] at h2
  have h3 := Nat.mul_le_mul_right S h1
  have h4 := lt_of_lt_of_le h2 h3
  rw [mul_comm] at h4
  exact lt_irrefl _ h4

/-- Live sources contribute one cost per occurrence. Reached nonsplit sources
are light, in a row core, or in the global band. -/
theorem known_band (hs : Short C n) (hC : C.WF) (Live H Core : Finset ℕ) (T lo hi : ℕ)
    (hcover : ∀ g ∈ visited C Live, g ∈ heavy C T → g ∈ Core ∨ g ∈ H)
    (htop : heavy C hi ⊆ H) :
    knownTotal C Live (fun _ => H) ≤
      (1 + 2 * (n+1) * T) * (bottomSet C Live).card + 2 * Core.card * lo + band C lo hi := by
  let D := fun l g => univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Ico (l+1) (5-1) ∧
    ∃ neg, e.pin = Pin.wire l g neg
  let L := fun l => (visited C Live).filter fun g => degTo C l g < T
  let K := fun l => Core.filter fun g => degTo C l g < lo
  let M := fun l => (range (C.width l)).filter fun g => lo ≤ degTo C l g ∧ degTo C l g < hi
  let U := fun l => (L l).biUnion (D l) ∪ (K l).biUnion (D l) ∪ (M l).biUnion (D l)
  have hG : (visited C Live).card ≤ (n+1) * (bottomSet C Live).card := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _e ∈ bottomSet C Live, (n+1) := sum_le_sum fun e _ => card_vicinity C hs e
      _ = _ := by simp [mul_comm]
  have hd (l g : ℕ) : (D l g).card = degTo C l g := (Wires5.degTo_eq_card _ _ _).symm
  have hlt (l k : ℕ) (G : Finset ℕ) :
      ((G.filter fun g => degTo C l g < k).biUnion (D l)).card ≤ G.card * k := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _g ∈ G.filter (fun g => degTo C l g < k), k := sum_le_sum fun g hg => by
          rw [hd]; exact (mem_filter.mp hg).2.le
      _ ≤ _ := by rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
  have hu (l : ℕ) : (U l).card ≤
      (n+1) * (bottomSet C Live).card * T + Core.card * lo + bandAt C l lo hi := by
    refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
      (Nat.add_le_add ((hlt l T _).trans (Nat.mul_le_mul_right _ hG)) (hlt l lo _))) ?_)
    exact card_biUnion_le.trans (le_of_eq (sum_congr rfl fun g _ => hd l g))
  have hK := Wires4.pin_count_layers C (Ico 1 (5-1)) (by decide) (fun j => Pin.known (knownSrc C Live (fun _ => H) j))
  rw [show knownTotal C Live (fun _ => H) = _ from hK.symm]
  refine (card_le_card (t := bottomSet C Live ∪ ({1, 2} : Finset ℕ).biUnion U) ?_).trans ?_
  · intro e he
    obtain ⟨_, hj, hk⟩ := mem_filter.mp he
    rcases known_visited C hs hC Live H e hj hk with h | ⟨l, hl, g, hg, hnh, hw, _, hj', hp⟩
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_biUnion.mpr ⟨l, hl, ?_⟩)
    have he' : e ∈ D l g := mem_filter.mpr ⟨mem_univ _, hj', hp⟩
    have heavy_of (x : ℕ) (hx : x ≤ degTo C l g) : g ∈ heavy C x := by
      simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hw, hx⟩)
      · unfold heavy; simp only [↓reduceIte]
        exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hw, hx⟩)
    by_cases ht : degTo C l g < T
    · exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨g, mem_filter.mpr ⟨hg,ht⟩,he'⟩))
    have hc := (hcover g hg (heavy_of _ (not_lt.mp ht))).resolve_right hnh
    by_cases hm : degTo C l g < lo
    · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨hc,hm⟩,he'⟩))
    have hi' : degTo C l g < hi := lt_of_not_ge fun h => hnh (htop (heavy_of _ h))
    exact mem_union_right _ (mem_biUnion.mpr ⟨g,mem_filter.mpr ⟨mem_range.mpr hw,not_lt.mp hm,hi'⟩,he'⟩)
  · refine (card_union_le _ _).trans ((Nat.add_le_add_left card_biUnion_le _).trans ?_)
    rw [sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    exact (Nat.add_le_add_left (Nat.add_le_add (hu 1) (hu 2)) _).trans (le_of_eq (by unfold band; ring))

end

end SelectiveLookup.Thm7.Interpolation
