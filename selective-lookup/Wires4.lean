module

public import Wires

/-!
# Depth-four bookkeeping: wires, prices and known pins

Finite counting for the assembly of Theorem 1 at depth four. Everything is
expressed through sets of pin positions `PinIx C`.

* `sum_price4_le`, `price4_nonneg`: the total price.
* `live_wires_le`, `card_live_le`: the bottom wires out of live gates.
* `not_medium_of_live`: no live wire enters a medium gate.
* `knownTotal_le`: the number of known pins.
* `hubTotal_mul_le`, `outWires_add`: hubs.
* `sum_medWires_le`, `exists_medWires_le`: disjoint bands.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

variable {b B d : ℕ}

namespace Wires4

/-! ## Lists and pin positions -/

theorem sum_fin_get {α : Type*} (l : List α) (g : α → ℕ) :
    ∑ k : Fin l.length, g (l.get k) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    show ∑ k : Fin (t.length + 1), g ((a :: t).get k) = _
    rw [Fin.sum_univ_succ]
    simp

theorem length_filter_eq_sum {α : Type*} (l : List α) (P : α → Bool) :
    (l.filter P).length = (l.map fun p => if P p = true then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : P a = true
    · simp [h, ih]; omega
    · simp [h, ih]

/-- Counting pin positions layer by layer. -/
theorem pin_count (C : Circuit b B d) (Q : ℕ → Pin → Bool) :
    (univ.filter fun e : PinIx C => Q e.1 e.pin = true).card =
      ∑ j ∈ range d, ∑ i ∈ range (C.width j), ((C.upper j i).pins.filter (Q j)).length := by
  rw [Finset.card_filter, Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range
      (fun j => ∑ i ∈ range (C.width j), ((C.upper j i).pins.filter (Q j)).length) d]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_sigma,
    ← Fin.sum_univ_eq_sum_range (fun i => ((C.upper j i).pins.filter (Q j)).length) (C.width j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [length_filter_eq_sum, ← sum_fin_get]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact if_congr Iff.rfl rfl rfl

/-- Counting pin positions in a set of layers. -/
theorem pin_count_layers (C : Circuit b B d) (J : Finset ℕ) (hJ : J ⊆ range d)
    (R : ℕ → Pin → Bool) :
    (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ J ∧ R e.1 e.pin = true).card =
      ∑ j ∈ J, ∑ i ∈ range (C.width j), ((C.upper j i).pins.filter (R j)).length := by
  have h := pin_count C (fun j p => decide (j ∈ J) && R j p)
  have e1 : (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ J ∧ R e.1 e.pin = true) =
      univ.filter fun e : PinIx C => (decide ((e.1 : ℕ) ∈ J) && R e.1 e.pin) = true := by
    apply Finset.filter_congr
    intro e _
    simp
  rw [e1, h]
  symm
  apply Finset.sum_subset_zero_on_sdiff hJ
  · intro j hj
    have : j ∉ J := (Finset.mem_sdiff.1 hj).2
    simp [this]
  · intro j hj
    simp [hj]

theorem src_eq_some_iff {C : Circuit b B d} (e : PinIx C) (s : ℕ) :
    e.src = some s ↔ 1 ≤ (e.1 : ℕ) ∧ ∃ neg, e.pin = Pin.wire 0 s neg := by
  unfold PinIx.src
  by_cases h : 1 ≤ (e.1 : ℕ)
  · simp only [h, ↓reduceIte, true_and]
    generalize e.pin = p
    cases p with
    | const v => simp [pinSrc0]
    | wire l i neg =>
      cases l with
      | zero => simp [pinSrc0]
      | succ l => simp [pinSrc0]
  · simp [h]

theorem src_ne_none_iff {C : Circuit b B d} (e : PinIx C) :
    e.src ≠ none ↔ 1 ≤ (e.1 : ℕ) ∧ ∃ s neg, e.pin = Pin.wire 0 s neg := by
  rw [Option.ne_none_iff_exists']
  constructor
  · rintro ⟨s, hs⟩
    obtain ⟨h1, neg, hp⟩ := (src_eq_some_iff e s).1 hs
    exact ⟨h1, s, neg, hp⟩
  · rintro ⟨h1, s, neg, hp⟩
    exact ⟨s, (src_eq_some_iff e s).2 ⟨h1, neg, hp⟩⟩

theorem wf_pin {C : Circuit b B d} (hC : C.WF) (e : PinIx C) (h1 : 1 ≤ (e.1 : ℕ)) {l g : ℕ}
    {neg : Bool} (hp : e.pin = Pin.wire l g neg) : l < (e.1 : ℕ) ∧ g < C.width l := by
  refine hC.wires e.1 h1 e.1.2 e.2.1 e.2.1.2 l g neg ?_
  rw [← hp]
  exact List.get_mem _ _

/-- `W_l` as a number of pin positions. -/
theorem outWires_eq_card (C : Circuit b B d) (l : ℕ) :
    C.outWires l =
      (univ.filter fun e : PinIx C => 1 ≤ (e.1 : ℕ) ∧ ∃ g neg, e.pin = Pin.wire l g neg).card := by
  have h := pin_count_layers C ((range d).filter (1 ≤ ·)) (Finset.filter_subset _ _)
    (fun _ p => match p with
      | .wire l' _ _ => l' == l
      | .const _ => false)
  refine (show C.outWires l = _ from h.symm).trans ?_
  congr 1
  apply Finset.filter_congr
  intro e _
  have he := e.1.2
  refine and_congr (by simp [he]) ?_
  generalize e.pin = p
  cases p with
  | const v => simp
  | wire l' g n => simp

/-- The bottom wires are counted by `W_0`. -/
theorem card_src (C : Circuit b B d) :
    (univ.filter fun e : PinIx C => e.src ≠ none).card = C.outWires 0 := by
  rw [outWires_eq_card]
  congr 1
  apply Finset.filter_congr
  intro e _
  exact src_ne_none_iff e

/-! ## W1: the total price -/

theorem price4_nonneg (C : Circuit b B d) (lo hi : ℕ) (e : PinIx C) : 0 ≤ price4 C lo hi e := by
  unfold price4
  split
  · exact le_rfl
  · split_ifs <;> positivity

/-- **W1.** The total price. -/
theorem sum_price4_le (C : Circuit b B d) (lo hi : ℕ) :
    ∑ e : PinIx C, price4 C lo hi e ≤
      (medWires C lo hi : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2 := by
  have h0 : (0 : ℝ) ≤ 1 / (b : ℝ) ^ 2 := by positivity
  have hpt : ∀ e : PinIx C, price4 C lo hi e ≤
      (if e.src ≠ none ∧ (e.1 : ℕ) = 1 ∧ IsMedium C 1 lo hi e.2.1 then (1 : ℝ) else 0) +
      (if e.src ≠ none then 1 / (b : ℝ) ^ 2 else 0) := by
    intro e
    unfold price4
    cases h : e.src with
    | none => simp
    | some s =>
      by_cases hm : (e.1 : ℕ) = 1 ∧ IsMedium C 1 lo hi e.2.1
      · simp only [hm, and_self, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true]
        linarith
      · simp only [hm, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_false, zero_add]
        exact le_rfl
  calc ∑ e : PinIx C, price4 C lo hi e
      ≤ ∑ e : PinIx C,
          ((if e.src ≠ none ∧ (e.1 : ℕ) = 1 ∧ IsMedium C 1 lo hi e.2.1 then (1 : ℝ) else 0) +
            (if e.src ≠ none then 1 / (b : ℝ) ^ 2 else 0)) :=
        Finset.sum_le_sum fun e _ => hpt e
    _ = (medWires C lo hi : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_boole, ← Finset.sum_filter, Finset.sum_const,
        card_src, nsmul_eq_mul]
      unfold medWires
      ring

/-! ## W2 and W3: live wires -/

theorem live_wire (C : Circuit b B d) (π : PA b B) (R : Finset (Fin B)) {e : PinIx C} {s : ℕ}
    (hs : s ∈ liveGates C π R) (he : e.src = some s) :
    survives (wireKills C) π e ∧ ∃ ij ∈ freeBits π R, touches (wireKills C) e ij.1 ij.2 := by
  unfold liveGates at hs
  obtain ⟨-, -, h2, ij, hij, v, hv⟩ := Finset.mem_filter.1 hs
  refine ⟨?_, ij, hij, v, s, he, hv⟩
  rintro i j v hπ ⟨s', hs', hk⟩
  rw [he] at hs'
  cases hs'
  exact h2 i j v hπ hk

theorem price_le_load (C : Circuit b B d) (lo hi : ℕ) (π : PA b B) {e : PinIx C} {i : Fin B}
    {j : Fin b} (h1 : survives (wireKills C) π e) (h2 : touches (wireKills C) e i j) :
    price4 C lo hi e ≤ load (wireKills C) (price4 C lo hi) π i j := by
  unfold load
  exact Finset.single_le_sum (f := price4 C lo hi) (fun x _ => price4_nonneg C lo hi x)
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩)

/-- **W3.** A bottom wire out of a live gate does not enter a medium gate of layer 1. -/
theorem not_medium_of_live (C : Circuit b B d) (lo hi : ℕ) (π : PA b B) (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1)
    {e : PinIx C} {s : ℕ} (hs : s ∈ liveGates C π R) (he : e.src = some s)
    (h1 : (e.1 : ℕ) = 1) : ¬ IsMedium C 1 lo hi e.2.1 := by
  intro hm
  obtain ⟨hsv, ij, hij, ht⟩ := live_wire C π R hs he
  have hp : price4 C lo hi e = 1 := by
    unfold price4
    rw [he]
    simp [h1, hm]
  have h3 := price_le_load C lo hi π hsv ht
  have h4 := hload ij.1 ij.2 (Finset.mem_filter.1 hij).2.2
  linarith

/-- **W2.** The bottom wires out of live gates number at most `b ^ 2` per free bit. -/
theorem live_wires_le (C : Circuit b B d) (lo hi : ℕ) (π : PA b B) (R : Finset (Fin B))
    (hb : 1 ≤ b)
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1) :
    (((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card : ℕ) : ℝ) ≤
      (b : ℝ) ^ 2 * (freeBits π R).card := by
  set N := univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb2 : (0 : ℝ) < (b : ℝ) ^ 2 := pow_pos (by linarith) 2
  have hprice : ∀ e ∈ N, 1 / (b : ℝ) ^ 2 ≤ price4 C lo hi e := by
    intro e he
    obtain ⟨s, -, hs⟩ := (Finset.mem_filter.1 he).2
    unfold price4
    rw [hs]
    simp only
    split_ifs
    · rw [div_le_one hb2]
      exact one_le_pow₀ hb1
    · exact le_rfl
  have hnn : ∀ (e : PinIx C) (ij : Fin B × Fin b),
      0 ≤ (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
        price4 C lo hi e else 0) := by
    intro e ij
    split_ifs
    · exact price4_nonneg C lo hi e
    · exact le_rfl
  have key : ∑ _e ∈ N, 1 / (b : ℝ) ^ 2 ≤
      ∑ ij ∈ freeBits π R, load (wireKills C) (price4 C lo hi) π ij.1 ij.2 := by
    calc ∑ _e ∈ N, 1 / (b : ℝ) ^ 2
        ≤ ∑ e ∈ N, ∑ ij ∈ freeBits π R,
            (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
              price4 C lo hi e else 0) := by
          refine Finset.sum_le_sum fun e he => ?_
          obtain ⟨s, hs, hsrc⟩ := (Finset.mem_filter.1 he).2
          obtain ⟨hsv, ij, hij, ht⟩ := live_wire C π R hs hsrc
          refine (hprice e he).trans ?_
          have h := Finset.single_le_sum
            (f := fun ij : Fin B × Fin b =>
              if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
                price4 C lo hi e else 0)
            (fun ij _ => hnn e ij) hij
          simpa [hsv, ht] using h
      _ ≤ ∑ e : PinIx C, ∑ ij ∈ freeBits π R,
            (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
              price4 C lo hi e else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun e _ _ => Finset.sum_nonneg fun ij _ => hnn e ij
      _ = ∑ ij ∈ freeBits π R, ∑ e : PinIx C,
            (if survives (wireKills C) π e ∧ touches (wireKills C) e ij.1 ij.2 then
              price4 C lo hi e else 0) := Finset.sum_comm
      _ = ∑ ij ∈ freeBits π R, load (wireKills C) (price4 C lo hi) π ij.1 ij.2 := by
          simp only [load, Finset.sum_filter]
  have hF : ∑ ij ∈ freeBits π R, load (wireKills C) (price4 C lo hi) π ij.1 ij.2 ≤
      ∑ _ij ∈ freeBits π R, (1 : ℝ) :=
    Finset.sum_le_sum fun ij hij => (hload ij.1 ij.2 (Finset.mem_filter.1 hij).2.2).le
  have h := key.trans hF
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one_div,
    div_le_iff₀ hb2] at h
  linarith

/-- **W2.** Every live gate has a bottom wire. -/
theorem card_live_le (C : Circuit b B d) (π : PA b B) (R : Finset (Fin B)) :
    (liveGates C π R).card ≤
      (univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card := by
  refine (Finset.card_le_card ?_).trans
    (Finset.card_image_le (f := fun e : PinIx C => e.src.getD 0))
  intro s hs
  have hs' := hs
  unfold liveGates at hs'
  obtain ⟨-, ⟨e, he⟩, -⟩ := Finset.mem_filter.1 hs'
  exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, he⟩, by simp [he]⟩

/-! ## W5: hubs -/

/-- At depth four, the degree of a layer-1 gate as a number of pin positions. -/
theorem degTo_eq_card (C : Circuit b B 4) (g : ℕ) :
    degTo C 1 g =
      (univ.filter fun e : PinIx C => (e.1 : ℕ) = 2 ∧ ∃ neg, e.pin = Pin.wire 1 g neg).card := by
  have hsub : Finset.Ico 2 3 ⊆ range 4 := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have h := pin_count_layers C (Finset.Ico 2 3) hsub
    (fun _ p => match p with
      | .wire l' g' _ => l' == 1 && g' == g
      | .const _ => false)
  refine (show degTo C 1 g = _ from h.symm).trans ?_
  congr 1
  apply Finset.filter_congr
  intro e _
  refine and_congr (by rw [Finset.mem_Ico]; omega) ?_
  generalize e.pin = p
  cases p with
  | const v => simp
  | wire l' g' n => simp

theorem sum_degTo_le (C : Circuit b B 4) (S : Finset ℕ) :
    ∑ g ∈ S, degTo C 1 g ≤ C.outWires 1 := by
  rw [outWires_eq_card]
  simp only [degTo_eq_card]
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro e he
    obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 he
    obtain ⟨-, h2, neg, hp⟩ := Finset.mem_filter.1 hg
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega, g, neg, hp⟩
  · intro g _ g' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e he he'
    obtain ⟨-, -, neg, hp⟩ := Finset.mem_filter.1 he
    obtain ⟨-, -, neg', hp'⟩ := Finset.mem_filter.1 he'
    rw [hp] at hp'
    cases hp'
    exact hne rfl

/-- **W5.** Hubs cost `hi` wires each. -/
theorem hubTotal_mul_le (C : Circuit b B 4) (hi : ℕ) :
    hubTotal C (Hub4 C hi) * hi ≤ C.outWires 1 := by
  set H := (range (C.width 1)).filter fun g => hi ≤ degTo C 1 g
  have h1 : hubTotal C (Hub4 C hi) ≤ H.card := by
    unfold hubTotal
    have h12 : Finset.Ico 1 (4 - 1) = {1, 2} := by decide
    rw [h12, Finset.sum_pair (by norm_num)]
    simp only [Hub4]
    simp only [↓reduceIte, OfNat.ofNat_ne_one, Finset.filter_empty, Finset.card_empty, add_zero]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  calc hubTotal C (Hub4 C hi) * hi ≤ H.card * hi := Nat.mul_le_mul_right _ h1
    _ = ∑ _g ∈ H, hi := by simp
    _ ≤ ∑ g ∈ H, degTo C 1 g := Finset.sum_le_sum fun g hg => (Finset.mem_filter.1 hg).2
    _ ≤ C.outWires 1 := sum_degTo_le C H

/-- **W5.** At depth four, `W = W_0 + W_1`. -/
theorem outWires_add (C : Circuit b B 4) : C.outWires 0 + C.outWires 1 = C.wires := by
  unfold Circuit.wires
  simp [Finset.sum_range_succ]

/-! ## W4: known pins -/

theorem known_one {C : Circuit b B d} {Live : Finset ℕ} {Hub : ℕ → Finset ℕ} {l g : ℕ}
    (h : knownSrc C Live Hub 1 l g = true) : l = 0 ∧ g ∈ Live := by
  have h' : knownSrc C Live Hub (0 + 1) l g = true := h
  rw [CubeCount.knownSrc_succ_zero] at h'
  simpa using h'

theorem known_two_zero {C : Circuit b B d} {Live : Finset ℕ} {Hub : ℕ → Finset ℕ} {g : ℕ}
    (h : knownSrc C Live Hub 2 0 g = true) : g ∈ Live := by
  have h' : knownSrc C Live Hub (1 + 1) 0 g = true := h
  rw [CubeCount.knownSrc_succ_of_lt C Live Hub (by norm_num)] at h'
  exact (known_one h').2

/-- A known gate of layer 1 is not a hub and has a pin from a live gate. -/
theorem known_two_one {C : Circuit b B 4} {Live : Finset ℕ} {Hub : ℕ → Finset ℕ} {g : ℕ}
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
    obtain ⟨rfl, hs⟩ := known_one (show knownSrc C Live Hub 1 l s = true from hk)
    let e : PinIx C := ⟨⟨1, by norm_num⟩, ⟨g, hg⟩, k⟩
    exact ⟨e, rfl, rfl, s, hs, (src_eq_some_iff e s).2 ⟨le_rfl, neg, hk'⟩⟩

theorem known_cases {C : Circuit b B 4} (hC : C.WF) {Live : Finset ℕ} {Hub : ℕ → Finset ℕ}
    (e : PinIx C) (hj : (e.1 : ℕ) ∈ Finset.Ico 1 3)
    (hk : Pin.known (knownSrc C Live Hub e.1) e.pin = true) :
    (∃ s ∈ Live, e.src = some s) ∨
      ((e.1 : ℕ) = 2 ∧ ∃ g neg, e.pin = Pin.wire 1 g neg ∧ g < C.width 1 ∧
        knownSrc C Live Hub 2 1 g = true) := by
  rw [Finset.mem_Ico] at hj
  cases hp : e.pin with
  | const v =>
    rw [hp] at hk
    simp [Pin.known] at hk
  | wire l g neg =>
    rw [hp] at hk
    simp only [Pin.known] at hk
    obtain ⟨hl, hg⟩ := wf_pin hC e hj.1 hp
    rcases (show (e.1 : ℕ) = 1 ∨ (e.1 : ℕ) = 2 by omega) with h1 | h2
    · rw [h1] at hk hl
      have hl0 : l = 0 := by omega
      subst hl0
      exact Or.inl ⟨g, (known_one hk).2, (src_eq_some_iff e g).2 ⟨hj.1, neg, hp⟩⟩
    · rw [h2] at hk hl
      rcases (show l = 0 ∨ l = 1 by omega) with rfl | rfl
      · exact Or.inl ⟨g, known_two_zero hk, (src_eq_some_iff e g).2 ⟨hj.1, neg, hp⟩⟩
      · exact Or.inr ⟨h2, g, neg, rfl, hg, hk⟩

/-- **W4**, counting form: the known pins are the bottom wires out of live
gates, and at most `lo` wires out of each known gate of layer 1. -/
theorem knownTotal_le_card (C : Circuit b B 4) (hC : C.WF) (lo hi : ℕ) (π : PA b B)
    (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1) :
    knownTotal C (liveGates C π R) (Hub4 C hi) ≤
      (univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card +
      lo * (univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card := by
  set Live := liveGates C π R
  set N := univ.filter fun e : PinIx C => ∃ s ∈ Live, e.src = some s
  have hsub : Finset.Ico 1 3 ⊆ range 4 := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have hK := pin_count_layers C (Finset.Ico 1 3) hsub
    (fun j => Pin.known (knownSrc C Live (Hub4 C hi) j))
  rw [show knownTotal C Live (Hub4 C hi) = _ from hK.symm]
  set G := (range (C.width 1)).filter fun g => knownSrc C Live (Hub4 C hi) 2 1 g = true
  set D : ℕ → Finset (PinIx C) := fun g =>
    univ.filter fun e : PinIx C => (e.1 : ℕ) = 2 ∧ ∃ neg, e.pin = Pin.wire 1 g neg
  have hD : ∀ g ∈ G, (D g).card ≤ lo := by
    intro g hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg
    obtain ⟨hnh, e, he1, he2, s, hs, hsrc⟩ := known_two_one (Finset.mem_range.1 hgw) hgk
    have hm := not_medium_of_live C lo hi π R hload hs hsrc he1
    rw [he2] at hm
    have hhub : ¬ hi ≤ degTo C 1 g := by
      intro hle
      apply hnh
      unfold Hub4
      simp only [↓reduceIte]
      exact Finset.mem_filter.2 ⟨hgw, hle⟩
    have : (D g).card = degTo C 1 g := (degTo_eq_card C g).symm
    unfold IsMedium at hm
    omega
  have hG : G.card ≤ N.card := by
    refine (Finset.card_le_card ?_).trans
      (Finset.card_image_le (f := fun e : PinIx C => (e.2.1 : ℕ)))
    intro g hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg
    obtain ⟨-, e, -, he2, s, hs, hsrc⟩ := known_two_one (Finset.mem_range.1 hgw) hgk
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, hsrc⟩, he2⟩
  have hKsub : (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Finset.Ico 1 3 ∧
      Pin.known (knownSrc C Live (Hub4 C hi) e.1) e.pin = true) ⊆ N ∪ G.biUnion D := by
    intro e he
    obtain ⟨-, hj, hk⟩ := Finset.mem_filter.1 he
    rcases known_cases hC e hj hk with h | ⟨h2, g, neg, hp, hgw, hgk⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, ?_, ?_⟩)
      · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hgw, hgk⟩
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, neg, hp⟩
  calc _ ≤ (N ∪ G.biUnion D).card := Finset.card_le_card hKsub
    _ ≤ N.card + (G.biUnion D).card := Finset.card_union_le _ _
    _ ≤ N.card + ∑ g ∈ G, (D g).card := Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ N.card + ∑ _g ∈ G, lo := Nat.add_le_add_left (Finset.sum_le_sum hD) _
    _ = N.card + lo * G.card := by simp [mul_comm]
    _ ≤ N.card + lo * N.card := Nat.add_le_add_left (Nat.mul_le_mul_left _ hG) _

/-- **W4.** The number of known pins. -/
theorem knownTotal_le (C : Circuit b B 4) (hC : C.WF) (lo hi : ℕ) (π : PA b B)
    (R : Finset (Fin B)) (hb : 1 ≤ b)
    (hload : ∀ i j, π i j = none → load (wireKills C) (price4 C lo hi) π i j < 1) :
    (knownTotal C (liveGates C π R) (Hub4 C hi) : ℝ) ≤
      (1 + lo) * ((b : ℝ) ^ 2 * (freeBits π R).card) := by
  have h1 := knownTotal_le_card C hC lo hi π R hload
  have h2 := live_wires_le C lo hi π R hb hload
  have h3 : (knownTotal C (liveGates C π R) (Hub4 C hi) : ℝ) ≤
      (1 + lo) *
        ((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card : ℝ) := by
    have : ((knownTotal C (liveGates C π R) (Hub4 C hi) : ℕ) : ℝ) ≤
        (((univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card +
          lo * (univ.filter fun e : PinIx C => ∃ s ∈ liveGates C π R, e.src = some s).card : ℕ) :
          ℝ) := Nat.cast_le.2 h1
    push_cast at this
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-! ## W6: disjoint bands -/

/-- **W6.** A gate is medium for at most one of a family of disjoint bands. -/
theorem sum_medWires_le (C : Circuit b B d) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ T, ∀ s' ∈ T, s < s' → hi s ≤ lo s') :
    ∑ s ∈ T, medWires C (lo s) (hi s) ≤ C.outWires 0 := by
  rw [← card_src]
  set A : ℕ → Finset (PinIx C) := fun s => univ.filter fun e : PinIx C =>
    e.src ≠ none ∧ (e.1 : ℕ) = 1 ∧ IsMedium C 1 (lo s) (hi s) e.2.1
  have hlt : ∀ s ∈ T, ∀ s' ∈ T, s < s' → Disjoint (A s) (A s') := by
    intro s hs s' hs' hss
    rw [Finset.disjoint_left]
    intro e he he'
    have h1 := (Finset.mem_filter.1 he).2.2.2
    have h2 := (Finset.mem_filter.1 he').2.2.2
    have h3 := h s hs s' hs' hss
    unfold IsMedium at h1 h2
    omega
  have hdis : ∀ s ∈ T, ∀ s' ∈ T, s ≠ s' → Disjoint (A s) (A s') := by
    intro s hs s' hs' hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact hlt s hs s' hs' h'
    · exact (hlt s' hs' s hs h').symm
  calc ∑ s ∈ T, medWires C (lo s) (hi s) = ∑ s ∈ T, (A s).card := rfl
    _ = (T.biUnion A).card := (Finset.card_biUnion hdis).symm
    _ ≤ (univ.filter fun e : PinIx C => e.src ≠ none).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨s, -, hs⟩ := Finset.mem_biUnion.1 he
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hs).2.1⟩

/-- **W6.** Some band has few medium wires. -/
theorem exists_medWires_le (C : Circuit b B d) (T : Finset ℕ) (lo hi : ℕ → ℕ)
    (h : ∀ s ∈ T, ∀ s' ∈ T, s < s' → hi s ≤ lo s') (hT : T.Nonempty) :
    ∃ s ∈ T, medWires C (lo s) (hi s) * T.card ≤ C.outWires 0 := by
  by_contra hcon
  have hcon : ∀ s ∈ T, C.outWires 0 < medWires C (lo s) (hi s) * T.card :=
    fun s hs => not_le.1 fun hle => hcon ⟨s, hs, hle⟩
  have h1 := sum_medWires_le C T lo hi h
  have h2 : ∑ _s ∈ T, C.outWires 0 < ∑ s ∈ T, medWires C (lo s) (hi s) * T.card :=
    Finset.sum_lt_sum_of_nonempty hT hcon
  rw [← Finset.sum_mul, Finset.sum_const, smul_eq_mul] at h2
  have h3 := Nat.mul_le_mul_right T.card h1
  rw [Nat.mul_comm] at h2
  omega

end Wires4

end SelectiveLookup

end

#print axioms SelectiveLookup.Wires4.sum_price4_le
#print axioms SelectiveLookup.Wires4.price4_nonneg
#print axioms SelectiveLookup.Wires4.live_wires_le
#print axioms SelectiveLookup.Wires4.card_live_le
#print axioms SelectiveLookup.Wires4.not_medium_of_live
#print axioms SelectiveLookup.Wires4.knownTotal_le
#print axioms SelectiveLookup.Wires4.hubTotal_mul_le
#print axioms SelectiveLookup.Wires4.outWires_add
#print axioms SelectiveLookup.Wires4.sum_medWires_le
#print axioms SelectiveLookup.Wires4.exists_medWires_le
