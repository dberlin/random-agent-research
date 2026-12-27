module

public import Thm7_Core4F
public import Wires5

/-! # Common bounded-reach accounting for assertions (i) and (ii)

Gate indices are sampled without a layer tag. Splitting the same index on all
intermediate layers costs at most three times the number of sampled indices.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup.Thm7

open Finset
open scoped Classical

noncomputable section

variable {b B d : ℕ} (C : Circuit b B d)

def Short (n : ℕ) : Prop := d = 4 ∨ d = 5 ∧ BoundedReach C n

def heavy (T : ℕ) : Finset ℕ :=
  topHubs C T ∪ if d = 5 then (range (C.width 2)).filter (fun g => T ≤ degTo C 2 g) else ∅

def vicinity (e : PinIx C) : Finset ℕ :=
  insert (e.2.1 : ℕ) (if d = 5 ∧ (e.1 : ℕ) = 1 then
    (range (C.width 2)).filter fun g => ∃ neg, Pin.wire 1 e.2.1 neg ∈ (C.upper 2 g).pins
    else ∅)

theorem card_vicinity {n : ℕ} (hs : Short C n) (e : PinIx C) :
    (vicinity C e).card ≤ n + 1 := by
  unfold vicinity
  refine (card_insert_le _ _).trans (Nat.add_le_add_right ?_ _)
  split_ifs with h
  · have hw := e.2.1.isLt
    conv_rhs at hw => rw [h.2]
    exact (hs.resolve_left (by have := h.1; omega)).2 _ hw
  · simp

theorem card_heavy {n : ℕ} (hs : Short C n) (T : ℕ) :
    (heavy C T).card * T ≤ C.wires := by
  have key (l : ℕ) : ((range (C.width l)).filter fun g => T ≤ degTo C l g).card * T ≤
      C.outWires l := by
    calc _ = ∑ _g ∈ (range (C.width l)).filter fun g => T ≤ degTo C l g, T := by simp
      _ ≤ ∑ g ∈ (range (C.width l)).filter fun g => T ≤ degTo C l g, degTo C l g :=
        sum_le_sum fun _ hg => (mem_filter.mp hg).2
      _ ≤ _ := Wires5.sum_degTo_le _ _ _
  rcases hs with rfl | ⟨rfl, _⟩
  · simp only [heavy, show ¬4 = 5 by decide, ↓reduceIte, union_empty]
    exact (card_topHubs_mul_le C T).trans (by have := Wires4.outWires_add C; omega)
  · simp only [heavy, ↓reduceIte]
    refine (Nat.mul_le_mul_right T (card_union_le _ _)).trans ?_
    rw [add_mul]
    exact (Nat.add_le_add (key 1) (key 2)).trans (by have := Wires5.outWires_add C; omega)

theorem out0_le {n : ℕ} (hs : Short C n) : C.outWires 0 ≤ C.wires := by
  rcases hs with rfl | ⟨rfl, _⟩
  · have := Wires4.outWires_add C; omega
  · have := Wires5.outWires_add C; omega

theorem split_le {n : ℕ} (hs : Short C n) (H : Finset ℕ) :
    hubTotal C (fun _ => H) ≤ 3 * H.card := by
  unfold hubTotal
  calc _ ≤ ∑ _l ∈ Ico 1 (d - 1), H.card :=
          sum_le_sum fun _ _ => card_le_card (filter_subset _ _)
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul, Nat.card_Ico]
      exact Nat.mul_le_mul_right _ (by rcases hs with rfl | ⟨rfl, _⟩ <;> decide)

def bottomSet (Live : Finset ℕ) : Finset (PinIx C) :=
  univ.filter fun e => ∃ s ∈ Live, e.src = some s

def visited (Live : Finset ℕ) := (bottomSet C Live).biUnion (vicinity C)

theorem known_visited {n : ℕ} (hs : Short C n) (hC : C.WF) (Live H : Finset ℕ)
    (e : PinIx C) (hj : (e.1 : ℕ) ∈ Ico 1 (d - 1))
    (hk : Pin.known (knownSrc C Live (fun _ => H) e.1) e.pin = true) :
    e ∈ bottomSet C Live ∨ ∃ l ∈ ({1, 2} : Finset ℕ), ∃ g ∈ visited C Live,
      g ∉ H ∧ g < C.width l ∧ (l = 2 → d = 5) ∧ (e.1 : ℕ) ∈ Ico (l + 1) (d - 1) ∧
      ∃ neg, e.pin = Pin.wire l g neg := by
  have direct (a : PinIx C) (ha : ∃ s ∈ Live, a.src = some s) : (a.2.1 : ℕ) ∈ visited C Live :=
    mem_biUnion.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩, mem_insert_self _ _⟩
  rcases hs with rfl | ⟨rfl, _⟩
  · rcases Wires4.known_cases hC e hj hk with h | ⟨h2, g, neg, hp, hw, hknown⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
    obtain ⟨hnh, a, _, hgate, ha⟩ := Wires4.known_two_one hw hknown
    exact Or.inr ⟨1, by simp, g, hgate ▸ direct a ha, hnh, hw, by simp,
      by rw [h2]; decide, neg, hp⟩
  · rcases Wires5.known_cases hC e hj hk with h | ⟨g, neg, hp, hl, hw, hknown⟩ |
        ⟨g, neg, hp, hl, hw, hknown⟩
    · exact Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)
    · obtain ⟨hnh, a, _, hgate, ha⟩ := Wires5.known_two_one hw hknown
      exact Or.inr ⟨1, by simp, g, hgate ▸ direct a ha, hnh, hw, by simp, hl, neg, hp⟩
    obtain ⟨hnh, a, ha2, hag, hak⟩ := Wires5.known_three_two hw hknown
    refine Or.inr ⟨2, by simp, g, ?_, hnh, hw, fun _ => rfl, hl, neg, hp⟩
    have hak' : Pin.known (knownSrc C Live (fun _ => H) a.1) a.pin = true := by
      rw [ha2]; exact hak
    rcases Wires5.known_cases hC a (by rw [ha2]; decide) hak' with
        ha | ⟨f, nf, hf, _, hfw, hfk⟩ | ⟨_, _, _, hbad, _⟩
    · exact hag ▸ direct a ha
    · obtain ⟨_, z, hz, hzf, hz'⟩ := Wires5.known_two_one hfw hfk
      refine mem_biUnion.mpr ⟨z, mem_filter.mpr ⟨mem_univ _, hz'⟩, mem_insert_of_mem ?_⟩
      simp only [hz, hzf, and_self, ↓reduceIte]
      refine mem_filter.mpr ⟨mem_range.mpr hw, nf, ?_⟩
      have hm : a.pin ∈ (C.upper a.1 a.2.1).pins := List.get_mem _ _
      rw [hf, hag, ha2] at hm
      exact hm
    · rw [ha2] at hbad; exact absurd hbad (by decide)

/-- All multiplicities are counted, but a reached destination pays its degree only once. -/
theorem known_short {n : ℕ} (hs : Short C n) (hC : C.WF) (Live H : Finset ℕ) (T : ℕ)
    (hcover : ∀ g ∈ visited C Live, g ∈ heavy C T → g ∈ H) :
    knownTotal C Live (fun _ => H) ≤ (1 + 2 * (n + 1) * T) * (bottomSet C Live).card := by
  let G := fun l => (visited C Live).filter fun g => degTo C l g < T
  let D := fun l g => univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Ico (l + 1) (d - 1) ∧
    ∃ neg, e.pin = Pin.wire l g neg
  let U := fun l => (G l).biUnion (D l)
  have hG : (visited C Live).card ≤ (n + 1) * (bottomSet C Live).card := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _e ∈ bottomSet C Live, (n+1) := sum_le_sum fun e _ => card_vicinity C hs e
      _ = _ := by simp [mul_comm]
  have hu (l : ℕ) : (U l).card ≤ (n + 1) * (bottomSet C Live).card * T := by
    refine card_biUnion_le.trans ?_
    calc _ ≤ ∑ _g ∈ G l, T := sum_le_sum fun g hg => by
          rw [show (D l g).card = degTo C l g from (Wires5.degTo_eq_card _ _ _).symm]
          exact (mem_filter.mp hg).2.le
      _ ≤ _ := by
          rw [sum_const, smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans hG)
  have hsub : Ico 1 (d - 1) ⊆ range d := by
    intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
  have hK := Wires4.pin_count_layers C _ hsub (fun j => Pin.known (knownSrc C Live (fun _ => H) j))
  rw [show knownTotal C Live (fun _ => H) = _ from hK.symm]
  refine (card_le_card (t := bottomSet C Live ∪ ({1, 2} : Finset ℕ).biUnion U) ?_).trans ?_
  · intro e he
    obtain ⟨_, hj, hk⟩ := mem_filter.mp he
    rcases known_visited C hs hC Live H e hj hk with h | ⟨l, hl, g, hg, hnh, hw, hd, hj', hp⟩
    · exact mem_union_left _ h
    refine mem_union_right _ (mem_biUnion.mpr ⟨l, hl, mem_biUnion.mpr
      ⟨g, mem_filter.mpr ⟨hg, lt_of_not_ge fun hle => hnh (hcover g hg ?_)⟩,
        mem_filter.mpr ⟨mem_univ _, hj', hp⟩⟩⟩)
    simp only [mem_insert, mem_singleton] at hl
    rcases hl with rfl | rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr hw, hle⟩)
    · unfold heavy; simp only [hd rfl, ↓reduceIte]
      exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr hw, hle⟩)
  · refine (card_union_le _ _).trans ((Nat.add_le_add_left card_biUnion_le _).trans ?_)
    rw [sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
    exact (Nat.add_le_add_left (Nat.add_le_add (hu 1) (hu 2)) _).trans (le_of_eq (by ring))

end

end SelectiveLookup.Thm7
