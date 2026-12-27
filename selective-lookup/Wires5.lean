module

public import Wires4
public import Pins

/-!
# Depth-five bookkeeping: wires, hubs and known pins

Finite counting for the assembly of Theorem 1 at depth five, the analogue of
`Wires4`. Layers are numbered from `0`; a depth-five circuit has layers
`0, 1, 2, 3` and the output layer `4`.

* `degTo_eq_card`, `sum_degTo_le`: degrees as numbers of pin positions.
* `knownTotal_le_card`, `knownTotal_le`: the number of known pins.
* `hubTotal_mul_le`, `outWires_add`: hubs.
* `sum_medOut_le`, `sum_med_le`, `exists_med_le`: disjoint bands.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

variable {b B d : ℕ}

namespace Wires5

/-! ## Degrees -/

/-- The degree of a gate of layer `l` as a number of pin positions. -/
theorem degTo_eq_card (C : Circuit b B d) (l g : ℕ) :
    degTo C l g =
      (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Finset.Ico (l + 1) (d - 1) ∧
        ∃ neg, e.pin = Pin.wire l g neg).card := by
  have hsub : Finset.Ico (l + 1) (d - 1) ⊆ range d := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have h := Wires4.pin_count_layers C (Finset.Ico (l + 1) (d - 1)) hsub
    (fun _ p => match p with
      | .wire l' g' _ => l' == l && g' == g
      | .const _ => false)
  refine (show degTo C l g = _ from h.symm).trans ?_
  congr 1
  apply Finset.filter_congr
  intro e _
  refine and_congr Iff.rfl ?_
  generalize e.pin = p
  cases p with
  | const v => simp
  | wire l' g' n => simp

/-- The degrees of distinct gates of layer `l` count distinct wires out of layer `l`. -/
theorem sum_degTo_le (C : Circuit b B d) (l : ℕ) (S : Finset ℕ) :
    ∑ g ∈ S, degTo C l g ≤ C.outWires l := by
  rw [Wires4.outWires_eq_card]
  simp only [degTo_eq_card]
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro e he
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 he
    obtain ⟨-, h2, neg, hp⟩ := Finset.mem_filter.1 hg
    rw [Finset.mem_Ico] at h2
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, g, neg, hp⟩
  · intro g _ g' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    obtain ⟨-, -, neg, hp⟩ := Finset.mem_filter.1 he
    obtain ⟨-, -, neg', hp'⟩ := Finset.mem_filter.1 he'
    rw [hp] at hp'
    cases hp'
    exact hne rfl

/-! ## V2: hubs -/

/-- **V2.** Hubs cost `hi` wires each. -/
theorem hubTotal_mul_le (C : Circuit b B 5) (hi : ℕ) :
    hubTotal C (Hub5 C hi) * hi ≤ C.outWires 1 + C.outWires 2 := by
  have key : ∀ l, ((range (C.width l)).filter fun g => hi ≤ degTo C l g).card * hi ≤
      C.outWires l := by
    intro l
    calc ((range (C.width l)).filter fun g => hi ≤ degTo C l g).card * hi
        = ∑ _g ∈ (range (C.width l)).filter fun g => hi ≤ degTo C l g, hi := by simp
      _ ≤ ∑ g ∈ (range (C.width l)).filter fun g => hi ≤ degTo C l g, degTo C l g :=
          Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2
      _ ≤ C.outWires l := sum_degTo_le C l _
  have hH1 : Hub5 C hi 1 = (range (C.width 1)).filter fun g => hi ≤ degTo C 1 g :=
    by simp [Hub5]
  have hH2 : Hub5 C hi 2 = (range (C.width 2)).filter fun g => hi ≤ degTo C 2 g :=
    by simp [Hub5]
  have hH3 : Hub5 C hi 3 = ∅ := by simp [Hub5]
  have h1 : hubTotal C (Hub5 C hi) ≤
      ((range (C.width 1)).filter fun g => hi ≤ degTo C 1 g).card +
        ((range (C.width 2)).filter fun g => hi ≤ degTo C 2 g).card := by
    unfold hubTotal
    have h123 : Finset.Ico 1 (5 - 1) = {1, 2, 3} := by decide
    rw [h123, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
    show ((Hub5 C hi 1).filter (· < C.width 1)).card +
      (((Hub5 C hi 2).filter (· < C.width 2)).card +
        ((Hub5 C hi 3).filter (· < C.width 3)).card) ≤ _
    rw [hH1, hH2, hH3, Finset.filter_empty, Finset.card_empty, Nat.add_zero]
    exact Nat.add_le_add (Finset.card_le_card (Finset.filter_subset _ _))
      (Finset.card_le_card (Finset.filter_subset _ _))
  calc hubTotal C (Hub5 C hi) * hi
      ≤ (((range (C.width 1)).filter fun g => hi ≤ degTo C 1 g).card +
          ((range (C.width 2)).filter fun g => hi ≤ degTo C 2 g).card) * hi :=
        Nat.mul_le_mul_right _ h1
    _ = ((range (C.width 1)).filter fun g => hi ≤ degTo C 1 g).card * hi +
          ((range (C.width 2)).filter fun g => hi ≤ degTo C 2 g).card * hi := Nat.add_mul _ _ _
    _ ≤ C.outWires 1 + C.outWires 2 := Nat.add_le_add (key 1) (key 2)

/-- **V2.** At depth five, `W = W_0 + W_1 + W_2`. -/
theorem outWires_add (C : Circuit b B 5) :
    C.outWires 0 + C.outWires 1 + C.outWires 2 = C.wires := by
  unfold Circuit.wires
  simp [Finset.sum_range_succ]

/-! ## V1: known pins -/

theorem known_three_zero {C : Circuit b B d} {Live : Finset ℕ} {Hub : ℕ → Finset ℕ} {g : ℕ}
    (h : knownSrc C Live Hub 3 0 g = true) : g ∈ Live := by
  have h' : knownSrc C Live Hub (2 + 1) 0 g = true := h
  rw [CubeCount.knownSrc_succ_of_lt C Live Hub (by norm_num)] at h'
  exact Wires4.known_two_zero h'

theorem known_three_one {C : Circuit b B d} {Live : Finset ℕ} {Hub : ℕ → Finset ℕ} {g : ℕ}
    (h : knownSrc C Live Hub 3 1 g = true) : knownSrc C Live Hub 2 1 g = true := by
  have h' : knownSrc C Live Hub (2 + 1) 1 g = true := h
  rw [CubeCount.knownSrc_succ_of_lt C Live Hub (by norm_num)] at h'
  exact h'

/-- A known gate of layer 1 is not a hub and has a pin from a live gate. -/
theorem known_two_one {C : Circuit b B 5} {Live : Finset ℕ} {Hub : ℕ → Finset ℕ} {g : ℕ}
    (hg : g < C.width 1) (h : knownSrc C Live Hub 2 1 g = true) :
    g ∉ Hub 1 ∧ ∃ e : PinIx C, (e.1 : ℕ) = 1 ∧ (e.2.1 : ℕ) = g ∧ ∃ s ∈ Live, e.src = some s := by
  have h' : knownSrc C Live Hub (1 + 1) 1 g = true := h
  rw [CubeCount.knownSrc_succ_self C Live Hub (by norm_num)] at h'
  rw [Bool.and_eq_true, List.any_eq_true] at h'
  obtain ⟨h1, p, hp, hk⟩ := h'
  refine ⟨by simpa using h1, ?_⟩
  obtain ⟨k, hk'⟩ := List.mem_iff_get.1 hp
  cases p with
  | const v => simp [Pin.known] at hk
  | wire l s neg =>
    obtain ⟨rfl, hs⟩ := Wires4.known_one (show knownSrc C Live Hub 1 l s = true from hk)
    let e : PinIx C := ⟨⟨1, by norm_num⟩, ⟨g, hg⟩, k⟩
    exact ⟨e, rfl, rfl, s, hs, (Wires4.src_eq_some_iff e s).2 ⟨le_rfl, neg, hk'⟩⟩

/-- A known gate of layer 2 is not a hub and has a known pin. -/
theorem known_three_two {C : Circuit b B 5} {Live : Finset ℕ} {Hub : ℕ → Finset ℕ} {g : ℕ}
    (hg : g < C.width 2) (h : knownSrc C Live Hub 3 2 g = true) :
    g ∉ Hub 2 ∧ ∃ e : PinIx C, (e.1 : ℕ) = 2 ∧ (e.2.1 : ℕ) = g ∧
      Pin.known (knownSrc C Live Hub 2) e.pin = true := by
  have h' : knownSrc C Live Hub (2 + 1) 2 g = true := h
  rw [CubeCount.knownSrc_succ_self C Live Hub (by norm_num)] at h'
  rw [Bool.and_eq_true, List.any_eq_true] at h'
  obtain ⟨h1, p, hp, hk⟩ := h'
  refine ⟨by simpa using h1, ?_⟩
  obtain ⟨k, hk'⟩ := List.mem_iff_get.1 hp
  let e : PinIx C := ⟨⟨2, by norm_num⟩, ⟨g, hg⟩, k⟩
  exact ⟨e, rfl, rfl,
    (congrArg (Pin.known (knownSrc C Live Hub 2)) (show e.pin = p from hk')).trans hk⟩

/-- A known pin of layers 1, 2, 3 is a bottom wire out of a live gate, or a
wire out of a known gate of layer 1, or a wire out of a known gate of layer 2. -/
theorem known_cases {C : Circuit b B 5} (hC : C.WF) {Live : Finset ℕ} {Hub : ℕ → Finset ℕ}
    (e : PinIx C) (hj : (e.1 : ℕ) ∈ Finset.Ico 1 4)
    (hk : Pin.known (knownSrc C Live Hub e.1) e.pin = true) :
    (∃ s ∈ Live, e.src = some s) ∨
      (∃ g neg, e.pin = Pin.wire 1 g neg ∧ (e.1 : ℕ) ∈ Finset.Ico (1 + 1) (5 - 1) ∧
        g < C.width 1 ∧ knownSrc C Live Hub 2 1 g = true) ∨
      (∃ g neg, e.pin = Pin.wire 2 g neg ∧ (e.1 : ℕ) ∈ Finset.Ico (2 + 1) (5 - 1) ∧
        g < C.width 2 ∧ knownSrc C Live Hub 3 2 g = true) := by
  rw [Finset.mem_Ico] at hj
  cases hp : e.pin with
  | const v =>
    rw [hp] at hk
    simp [Pin.known] at hk
  | wire l g neg =>
    rw [hp] at hk
    simp only [Pin.known] at hk
    obtain ⟨hl, hg⟩ := Wires4.wf_pin hC e hj.1 hp
    have hsrc : l = 0 → e.src = some g := fun h0 =>
      (Wires4.src_eq_some_iff e g).2 ⟨hj.1, neg, by rw [hp, h0]⟩
    rcases (show (e.1 : ℕ) = 1 ∨ (e.1 : ℕ) = 2 ∨ (e.1 : ℕ) = 3 by omega) with h1 | h2 | h3
    · rw [h1] at hk hl
      have hl0 : l = 0 := by omega
      subst hl0
      exact Or.inl ⟨g, (Wires4.known_one hk).2, hsrc rfl⟩
    · rw [h2] at hk hl
      rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨g, Wires4.known_two_zero hk, hsrc rfl⟩
      · exact Or.inr (Or.inl ⟨g, neg, rfl, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hg, hk⟩)
    · rw [h3] at hk hl
      rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
      · exact Or.inl ⟨g, known_three_zero hk, hsrc rfl⟩
      · exact Or.inr (Or.inl ⟨g, neg, rfl, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hg,
          known_three_one hk⟩)
      · exact Or.inr (Or.inr ⟨g, neg, rfl, Finset.mem_Ico.2 ⟨by omega, by omega⟩, hg, hk⟩)

/-- **V1**, counting form: the known pins are the bottom wires out of live
gates, fewer than `lo` wires out of each known gate of layer 1, fewer than `lo`
wires out of each known gate of layer 2 of degree below `lo`, and the wires
out of medium gates of layer 2. -/
theorem knownTotal_le_card (C : Circuit b B 5) (hC : C.WF) (lo hi : ℕ) (π : PA b B)
    (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1) :
    knownTotal C (liveGates C π R) (Hub5 C hi) ≤
      (univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card *
        (1 + lo) ^ 2 + medOut C lo hi := by
  set Live := liveGates C π R
  set N := univ.filter fun e : PinIx C => ∃ s ∈ Live, e.src = some s
  have hH1 : Hub5 C hi 1 = (range (C.width 1)).filter fun g => hi ≤ degTo C 1 g :=
    by simp [Hub5]
  have hH2 : Hub5 C hi 2 = (range (C.width 2)).filter fun g => hi ≤ degTo C 2 g :=
    by simp [Hub5]
  have hsub : Finset.Ico 1 4 ⊆ range 5 := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have hK := Wires4.pin_count_layers C (Finset.Ico 1 4) hsub
    (fun j => Pin.known (knownSrc C Live (Hub5 C hi) j))
  rw [show knownTotal C Live (Hub5 C hi) = _ from hK.symm]
  set G1 := (range (C.width 1)).filter fun g => knownSrc C Live (Hub5 C hi) 2 1 g = true
  set G2 := (range (C.width 2)).filter fun g => knownSrc C Live (Hub5 C hi) 3 2 g = true
  set D : ℕ → ℕ → Finset (PinIx C) := fun l g =>
    univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Finset.Ico (l + 1) (5 - 1) ∧
      ∃ neg, e.pin = Pin.wire l g neg
  have hDc : ∀ l g, (D l g).card = degTo C l g := fun l g => (degTo_eq_card C l g).symm
  -- layer 1
  have hD1 : ∀ g ∈ G1, (D 1 g).card ≤ lo := by
    intro g hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg
    obtain ⟨hnh, e, he1, he2, s, hs, hsrc⟩ := known_two_one (Finset.mem_range.1 hgw) hgk
    have hm := Wires4.not_medium_of_live C lo hi π R hload hs hsrc he1
    rw [he2] at hm
    have hhub : ¬ hi ≤ degTo C 1 g := by
      intro hle
      apply hnh
      rw [hH1]
      exact Finset.mem_filter.2 ⟨hgw, hle⟩
    rw [hDc]
    unfold IsMedium at hm
    omega
  have hG1 : G1.card ≤ N.card := by
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (f := fun e : PinIx C => (e.2.1 : ℕ)))
    intro g hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg
    obtain ⟨-, e, -, he2, s, hs, hsrc⟩ := known_two_one (Finset.mem_range.1 hgw) hgk
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, hsrc⟩, he2⟩
  set M := N ∪ G1.biUnion (D 1)
  have hM : M.card ≤ N.card + lo * N.card := by
    calc M.card ≤ N.card + (G1.biUnion (D 1)).card := Finset.card_union_le _ _
      _ ≤ N.card + ∑ g ∈ G1, (D 1 g).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ N.card + ∑ _g ∈ G1, lo := Nat.add_le_add_left (Finset.sum_le_sum hD1) _
      _ = N.card + lo * G1.card := by simp [mul_comm]
      _ ≤ N.card + lo * N.card := Nat.add_le_add_left (Nat.mul_le_mul_left _ hG1) _
  -- layer 2
  set K2 := univ.filter fun e : PinIx C => (e.1 : ℕ) = 2 ∧
    Pin.known (knownSrc C Live (Hub5 C hi) 2) e.pin = true
  have hK2 : K2 ⊆ M := by
    intro e he
    obtain ⟨-, h2, hk⟩ := Finset.mem_filter.1 he
    have hk' : Pin.known (knownSrc C Live (Hub5 C hi) e.1) e.pin = true := by
      rw [h2]
      exact hk
    rcases known_cases hC e (Finset.mem_Ico.2 ⟨by omega, by omega⟩) hk' with
      h | ⟨g, neg, hp, hj, hgw, hgk⟩ | ⟨g, neg, hp, hj, hgw, hgk⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hgw, hgk⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj, neg, hp⟩
    · rw [Finset.mem_Ico] at hj
      omega
  have hG2 : G2.card ≤ M.card := by
    refine ((Finset.card_le_card ?_).trans
      (Finset.card_image_le (f := fun e : PinIx C => (e.2.1 : ℕ)))).trans
      (Finset.card_le_card hK2)
    intro g hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg
    obtain ⟨-, e, he1, he2, hk⟩ := known_three_two (Finset.mem_range.1 hgw) hgk
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he1, hk⟩, he2⟩
  have hD2 : ∑ g ∈ G2, (D 2 g).card ≤ lo * G2.card + medOut C lo hi := by
    simp only [hDc]
    rw [← Finset.sum_filter_add_sum_filter_not G2 (fun g => degTo C 2 g < lo)]
    refine Nat.add_le_add ?_ ?_
    · calc ∑ g ∈ G2.filter (fun g => degTo C 2 g < lo), degTo C 2 g
          ≤ ∑ _g ∈ G2.filter (fun g => degTo C 2 g < lo), lo :=
            Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2.le
        _ = lo * (G2.filter (fun g => degTo C 2 g < lo)).card := by simp [mul_comm]
        _ ≤ lo * G2.card :=
            Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))
    · unfold medOut
      apply Finset.sum_le_sum_of_subset
      intro g hg
      obtain ⟨hg2, hnlo⟩ := Finset.mem_filter.1 hg
      obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg2
      obtain ⟨hnh, -⟩ := known_three_two (Finset.mem_range.1 hgw) hgk
      have hhub : ¬ hi ≤ degTo C 2 g := by
        intro hle
        apply hnh
        rw [hH2]
        exact Finset.mem_filter.2 ⟨hgw, hle⟩
      refine Finset.mem_filter.2 ⟨hgw, ?_⟩
      unfold IsMedium
      omega
  -- all known pins
  have hKsub : (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Finset.Ico 1 4 ∧
      Pin.known (knownSrc C Live (Hub5 C hi) e.1) e.pin = true) ⊆ M ∪ G2.biUnion (D 2) := by
    intro e he
    obtain ⟨-, hj, hk⟩ := Finset.mem_filter.1 he
    rcases known_cases hC e hj hk with
      h | ⟨g, neg, hp, hj', hgw, hgk⟩ | ⟨g, neg, hp, hj', hgw, hgk⟩
    · exact Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, ?_, ?_⟩))
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hgw, hgk⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj', neg, hp⟩
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hgw, hgk⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj', neg, hp⟩
  have h1 : (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Finset.Ico 1 4 ∧
      Pin.known (knownSrc C Live (Hub5 C hi) e.1) e.pin = true).card ≤
      M.card + (lo * G2.card + medOut C lo hi) := by
    calc _ ≤ (M ∪ G2.biUnion (D 2)).card := Finset.card_le_card hKsub
      _ ≤ M.card + (G2.biUnion (D 2)).card := Finset.card_union_le _ _
      _ ≤ M.card + ∑ g ∈ G2, (D 2 g).card := Nat.add_le_add_left Finset.card_biUnion_le _
      _ ≤ M.card + (lo * G2.card + medOut C lo hi) := Nat.add_le_add_left hD2 _
  have h2 : lo * G2.card ≤ lo * (N.card + lo * N.card) :=
    Nat.mul_le_mul_left _ (hG2.trans hM)
  have h3 : N.card * (1 + lo) ^ 2 = N.card + lo * N.card + lo * (N.card + lo * N.card) := by
    ring
  rw [h3]
  omega

/-- **V1.** The number of known pins. -/
theorem knownTotal_le (C : Circuit b B 5) (hC : C.WF) (lo hi : ℕ) (π : PA b B)
    (R : Finset (Fin B)) (hb : 1 ≤ b)
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1) :
    (knownTotal C (liveGates C π R) (Hub5 C hi) : ℝ) ≤
      (1 + lo) ^ 2 * ((b : ℝ) ^ 2 * (freeBits π R).card) + medOut C lo hi := by
  have h1 := knownTotal_le_card C hC lo hi π R hload
  have h2 := Wires4.live_wires_le C lo hi π R hb hload
  have h3 : (knownTotal C (liveGates C π R) (Hub5 C hi) : ℝ) ≤
      ((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card : ℝ) *
        (1 + lo) ^ 2 + medOut C lo hi := by
    exact_mod_cast h1
  have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (1 + (lo : ℝ)) ^ 2)
  linarith

/-! ## V3: disjoint bands -/

/-- **V3.** A gate of layer 2 is medium for at most one of a family of disjoint bands. -/
theorem sum_medOut_le (C : Circuit b B d) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ T, ∀ s' ∈ T, s < s' → hi s ≤ lo s') :
    ∑ s ∈ T, medOut C (lo s) (hi s) ≤ C.outWires 2 := by
  set A : ℕ → Finset ℕ := fun s =>
    (range (C.width 2)).filter fun g => IsMedium C 2 (lo s) (hi s) g
  have hlt : ∀ s ∈ T, ∀ s' ∈ T, s < s' → Disjoint (A s) (A s') := by
    intro s hs s' hs' hss
    rw [Finset.disjoint_left]
    intro g hg hg'
    have h1 := (Finset.mem_filter.1 hg).2
    have h2 := (Finset.mem_filter.1 hg').2
    have h3 := h s hs s' hs' hss
    unfold IsMedium at h1 h2
    omega
  have hdis : (T : Set ℕ).PairwiseDisjoint A := by
    intro s hs s' hs' hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hlt s (Finset.mem_coe.1 hs) s' (Finset.mem_coe.1 hs') h'
    · exact (hlt s' (Finset.mem_coe.1 hs') s (Finset.mem_coe.1 hs) h').symm
  calc ∑ s ∈ T, medOut C (lo s) (hi s) = ∑ s ∈ T, ∑ g ∈ A s, degTo C 2 g := rfl
    _ = ∑ g ∈ T.biUnion A, degTo C 2 g := (Finset.sum_biUnion hdis).symm
    _ ≤ C.outWires 2 := sum_degTo_le C 2 _

/-- **V3.** The medium wires of a family of disjoint bands. -/
theorem sum_med_le (C : Circuit b B d) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ T, ∀ s' ∈ T, s < s' → hi s ≤ lo s') :
    ∑ s ∈ T, (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) ≤
      C.outWires 0 + C.outWires 2 := by
  rw [Finset.sum_add_distrib]
  exact Nat.add_le_add (Wires4.sum_medWires_le C T lo hi h) (sum_medOut_le C T lo hi h)

/-- **V3.** Some band has few medium wires. -/
theorem exists_med_le (C : Circuit b B d) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ T, ∀ s' ∈ T, s < s' → hi s ≤ lo s') (hT : T.Nonempty) :
    ∃ s ∈ T, (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) * T.card ≤
      C.outWires 0 + C.outWires 2 := by
  by_contra hcon
  have hcon : ∀ s ∈ T, C.outWires 0 + C.outWires 2 <
      (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) * T.card :=
    fun s hs => not_le.1 fun hle => hcon ⟨s, hs, hle⟩
  have h1 := sum_med_le C T lo hi h
  have h2 : ∑ _s ∈ T, (C.outWires 0 + C.outWires 2) <
      ∑ s ∈ T, (medWires C (lo s) (hi s) + medOut C (lo s) (hi s)) * T.card :=
    Finset.sum_lt_sum_of_nonempty hT hcon
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_right T.card h1
  rw [Nat.mul_comm] at h2
  omega

end Wires5

end SelectiveLookup

end

#print axioms SelectiveLookup.Wires5.knownTotal_le_card
#print axioms SelectiveLookup.Wires5.knownTotal_le
#print axioms SelectiveLookup.Wires5.hubTotal_mul_le
#print axioms SelectiveLookup.Wires5.outWires_add
#print axioms SelectiveLookup.Wires5.sum_med_le
#print axioms SelectiveLookup.Wires5.exists_med_le
