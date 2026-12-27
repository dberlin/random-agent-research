module

public import Thm7_Select

/-!
# Theorem 7: depth-four bookkeeping of the sunflower restriction

* `selPA F X`: reveal every bit outside `F` (so `freeBits (selPA F X) (freeRows F) = F`).
* `Hub7 H1`: the hubs, all in layer 1.
* `live_wires_le7`: with the price `1 / d₀` per bottom wire, the bottom wires out
  of live gates number at most `d₀` per free bit.
* `knownTotal_le7`: the known pins are the bottom wires out of live gates (`N`),
  plus the wires to layer 2 out of the known gates of layer 1: at most `T` per
  light gate (at most `|N|` of them), at most `lo` per expensive gate (all in a
  given `Core`), and the band mass `bandMass C lo hi` for the gates of the band
  `[lo, hi)`; gates of degree at least `hi` are hubs.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Thm7

variable {b B d : ℕ}

/-- Reveal every bit outside `F`. -/
def selPA (F : Finset (Fin B × Fin b)) (X : Addr b B) : PA b B :=
  fun i j => if (i, j) ∈ F then none else some (X i j)

theorem selPA_agrees (F : Finset (Fin B × Fin b)) (X : Addr b B) : (selPA F X).Agrees X := by
  intro i j v h
  unfold selPA at h
  split_ifs at h
  exact Option.some_injective _ h

theorem freeBits_selPA (F : Finset (Fin B × Fin b)) (X : Addr b B) :
    freeBits (selPA F X) (freeRows F) = F := by
  ext ij
  unfold freeBits selPA
  simp only [mem_filter, mem_univ, true_and, ite_eq_left_iff, reduceCtorEq, imp_false, not_not]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨mem_image.2 ⟨ij, h, rfl⟩, h⟩

/-- The hubs of the depth-four restriction of Theorem 7: a set of gates of layer 1. -/
def Hub7 (H1 : Finset ℕ) : ℕ → Finset ℕ := fun j => if j = 1 then H1 else ∅

/-- Gates of layer 1 with at least `hi` wires to layer 2. -/
def topHubs (C : Circuit b B d) (hi : ℕ) : Finset ℕ :=
  (range (C.width 1)).filter fun g => hi ≤ degTo C 1 g

/-- The total degree of the gates of the band `[lo, hi)` of layer 1. -/
def bandMass (C : Circuit b B d) (lo hi : ℕ) : ℕ :=
  ∑ g ∈ (range (C.width 1)).filter (fun g => lo ≤ degTo C 1 g ∧ degTo C 1 g < hi), degTo C 1 g

theorem hubTotal_Hub7_le (C : Circuit b B 4) (H1 : Finset ℕ) :
    hubTotal C (Hub7 H1) ≤ H1.card := by
  unfold hubTotal
  have h12 : Finset.Ico 1 (4 - 1) = {1, 2} := by decide
  rw [h12, Finset.sum_pair (by norm_num)]
  simp only [Hub7, ↓reduceIte, OfNat.ofNat_ne_one, Finset.filter_empty, Finset.card_empty,
    add_zero]
  exact Finset.card_le_card (Finset.filter_subset _ _)

theorem card_topHubs_mul_le (C : Circuit b B 4) (hi : ℕ) :
    (topHubs C hi).card * hi ≤ C.outWires 1 := by
  calc (topHubs C hi).card * hi = ∑ _g ∈ topHubs C hi, hi := by simp
    _ ≤ ∑ g ∈ topHubs C hi, degTo C 1 g :=
        Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2
    _ ≤ C.outWires 1 := Wires4.sum_degTo_le C _

/-- The band masses of disjoint bands add up to at most `W₁`. -/
theorem sum_bandMass_le (C : Circuit b B 4) (S : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ S, ∀ s' ∈ S, s < s' → hi s ≤ lo s') :
    ∑ s ∈ S, bandMass C (lo s) (hi s) ≤ C.outWires 1 := by
  unfold bandMass
  rw [← Finset.sum_biUnion]
  · exact Wires4.sum_degTo_le C _
  · intro s hs s' hs' hne
    rw [Function.onFun, Finset.disjoint_left]
    intro g hg hg'
    have a := (Finset.mem_filter.1 hg).2
    have a' := (Finset.mem_filter.1 hg').2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := h s hs s' hs' hlt; omega
    · have := h s' hs' s hs hlt; omega

/-- **Live wires.** With the price `1 / d₀`, at most `d₀` live bottom wires per free bit. -/
theorem live_wires_le7 (C : Circuit b B d) (d₀ : ℕ) (hd₀ : 0 < d₀) (π : PA b B)
    (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (price7 C d₀) π i j < 1) :
    (((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card : ℕ) : ℝ) ≤
      (d₀ : ℝ) * (freeBits π R).card := by
  set N := univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s
  have hd : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  have hprice : ∀ e ∈ N, 1 / (d₀ : ℝ) ≤ price7 C d₀ e := by
    intro e he
    obtain ⟨s, -, hs⟩ := (Finset.mem_filter.1 he).2
    unfold price7
    rw [hs]
    simp
  have hnn : ∀ (e : PinIx C) (ij : Fin B × Fin b),
      0 ≤ (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
        price7 C d₀ e else 0) := by
    intro e ij
    split_ifs
    · exact price7_nonneg C d₀ e
    · exact le_rfl
  have key : ∑ _e ∈ N, 1 / (d₀ : ℝ) ≤
      ∑ ij ∈ freeBits π R, load (wireKills C) (price7 C d₀) π ij.1 ij.2 := by
    calc ∑ _e ∈ N, 1 / (d₀ : ℝ)
        ≤ ∑ e ∈ N, ∑ ij ∈ freeBits π R,
            (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
              price7 C d₀ e else 0) := by
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨s, hs, hsrc⟩ := (Finset.mem_filter.1 he).2
          obtain ⟨hsv, ij, hij, ht⟩ := Wires4.live_wire C π R hs hsrc
          refine (hprice e he).trans ?_
          have h := Finset.single_le_sum
            (f := fun ij : Fin B × Fin b =>
              if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
                price7 C d₀ e else 0)
            (fun ij _ => hnn e ij) hij
          simpa [hsv, ht] using h
      _ ≤ ∑ e : PinIx C, ∑ ij ∈ freeBits π R,
            (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
              price7 C d₀ e else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun e _ _ => Finset.sum_nonneg fun ij _ => hnn e ij
      _ = ∑ ij ∈ freeBits π R, ∑ e : PinIx C,
            (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
              price7 C d₀ e else 0) := Finset.sum_comm
      _ = ∑ ij ∈ freeBits π R, load (wireKills C) (price7 C d₀) π ij.1 ij.2 := by
          simp only [load, Finset.sum_filter]
  have hF : ∑ ij ∈ freeBits π R, load (wireKills C) (price7 C d₀) π ij.1 ij.2 ≤
      ∑ _ij ∈ freeBits π R, (1 : ℝ) :=
    Finset.sum_le_sum fun ij hij => (hload ij.1 ij.2 (Finset.mem_filter.1 hij).2.2).le
  have h := key.trans hF
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one_div,
    div_le_iff₀ hd] at h
  linarith

/-- **Known pins at depth four.** -/
theorem knownTotal_le7 (C : Circuit b B 4) (hC : C.WF) (Live : Finset ℕ) (H1 : Finset ℕ)
    (T lo hi : ℕ) (Core : Finset ℕ)
    (hreach : ∀ g, g < C.width 1 → g ∉ H1 →
      (∃ e : PinIx C, (e.1 : ℕ) = 1 ∧ (e.2.1 : ℕ) = g ∧ ∃ s ∈ Live, e.src = some s) →
      T ≤ degTo C 1 g → degTo C 1 g < lo → g ∈ Core)
    (htop : ∀ g, g < C.width 1 → hi ≤ degTo C 1 g → g ∈ H1) :
    knownTotal C Live (Hub7 H1) ≤
      (univ.filter fun e : PinIx C => ∃ s ∈ Live, e.src = some s).card +
      T * (univ.filter fun e : PinIx C => ∃ s ∈ Live, e.src = some s).card +
      lo * Core.card + bandMass C lo hi := by
  set N := univ.filter fun e : PinIx C => ∃ s ∈ Live, e.src = some s
  have hsub : Finset.Ico 1 3 ⊆ range 4 := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have hK := Wires4.pin_count_layers C (Finset.Ico 1 3) hsub
    (fun j => Pin.known (knownSrc C Live (Hub7 H1) j))
  rw [show knownTotal C Live (Hub7 H1) = _ from hK.symm]
  set G := (range (C.width 1)).filter fun g => knownSrc C Live (Hub7 H1) 2 1 g = true
  set D : ℕ → Finset (PinIx C) := fun g =>
    univ.filter fun e : PinIx C => (e.1 : ℕ) = 2 ∧ ∃ neg, e.pin = Pin.wire 1 g neg
  have hDc : ∀ g, (D g).card = degTo C 1 g := fun g => (Wires4.degTo_eq_card C g).symm
  have hG : G.card ≤ N.card := by
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (f := fun e : PinIx C => (e.2.1 : ℕ)))
    intro g hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg
    obtain ⟨-, e, -, he2, s, hs, hsrc⟩ := Wires4.known_two_one (Finset.mem_range.1 hgw) hgk
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, hsrc⟩, he2⟩
  have hKsub : (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Finset.Ico 1 3 ∧
      Pin.known (knownSrc C Live (Hub7 H1) e.1) e.pin = true) ⊆ N ∪ G.biUnion D := by
    intro e he
    obtain ⟨-, hj, hk⟩ := Finset.mem_filter.1 he
    rcases Wires4.known_cases hC e hj hk with h | ⟨h2, g, neg, hp, hgw, hgk⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hgw, hgk⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, neg, hp⟩
  -- split the known gates of layer 1
  set G1 := G.filter fun g => degTo C 1 g < T
  set G2 := G.filter fun g => T ≤ degTo C 1 g ∧ degTo C 1 g < lo
  set G3 := G.filter fun g => ¬ degTo C 1 g < T ∧ ¬ (T ≤ degTo C 1 g ∧ degTo C 1 g < lo)
  have hsplit : ∑ g ∈ G, degTo C 1 g =
      ∑ g ∈ G1, degTo C 1 g + ∑ g ∈ G2, degTo C 1 g + ∑ g ∈ G3, degTo C 1 g := by
    rw [← Finset.sum_filter_add_sum_filter_not G (fun g => degTo C 1 g < T),
      ← Finset.sum_filter_add_sum_filter_not (G.filter fun g => ¬ degTo C 1 g < T)
        (fun g => T ≤ degTo C 1 g ∧ degTo C 1 g < lo)]
    simp only [Finset.filter_filter, G1, G2, G3]
    have e2 : (G.filter fun g => ¬ degTo C 1 g < T ∧ (T ≤ degTo C 1 g ∧ degTo C 1 g < lo)) =
        G.filter fun g => T ≤ degTo C 1 g ∧ degTo C 1 g < lo :=
      Finset.filter_congr fun g _ => by omega
    rw [e2]
    ring
  have h1 : ∑ g ∈ G1, degTo C 1 g ≤ T * N.card := by
    calc ∑ g ∈ G1, degTo C 1 g ≤ ∑ _g ∈ G1, T :=
          Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2.le
      _ = T * G1.card := by simp [mul_comm]
      _ ≤ T * N.card := Nat.mul_le_mul_left _
          ((Finset.card_le_card (Finset.filter_subset _ _)).trans hG)
  have h2 : ∑ g ∈ G2, degTo C 1 g ≤ lo * Core.card := by
    have hsubC : G2 ⊆ Core := by
      intro g hg
      obtain ⟨hgG, hT, hlo⟩ := Finset.mem_filter.1 hg
      obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hgG
      obtain ⟨hnh, hex⟩ := Wires4.known_two_one (Finset.mem_range.1 hgw) hgk
      refine hreach g (Finset.mem_range.1 hgw) ?_ hex hT hlo
      simpa [Hub7] using hnh
    calc ∑ g ∈ G2, degTo C 1 g ≤ ∑ _g ∈ G2, lo :=
          Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2.2.le
      _ = lo * G2.card := by simp [mul_comm]
      _ ≤ lo * Core.card := Nat.mul_le_mul_left _ (Finset.card_le_card hsubC)
  have h3 : ∑ g ∈ G3, degTo C 1 g ≤ bandMass C lo hi := by
    unfold bandMass
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _
    intro g hg
    obtain ⟨hgG, hnT, hn2⟩ := Finset.mem_filter.1 hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hgG
    obtain ⟨hnh, -⟩ := Wires4.known_two_one (Finset.mem_range.1 hgw) hgk
    refine Finset.mem_filter.2 ⟨hgw, by omega, ?_⟩
    by_contra hc
    exact hnh (by simpa [Hub7] using htop g (Finset.mem_range.1 hgw) (by omega))
  calc _ ≤ (N ∪ G.biUnion D).card := Finset.card_le_card hKsub
    _ ≤ N.card + (G.biUnion D).card := Finset.card_union_le _ _
    _ ≤ N.card + ∑ g ∈ G, (D g).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ = N.card + ∑ g ∈ G, degTo C 1 g := by simp only [hDc]
    _ ≤ _ := by rw [hsplit]; omega

end Thm7

end

end SelectiveLookup
