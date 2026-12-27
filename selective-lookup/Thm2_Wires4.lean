module

public import Theorem2Statement
public import Thm2_Live
public import Thm2_Scale

/-!
# Theorem 2, depth four: prices, hubs and known pins

The hubs are a set `Hs` of gates of layer 1. A bottom wire `e` costs
`min 1 (cc (1 + d_e))`, where `d_e` is the degree of its destination when the
wire enters a gate of layer 1 that is not a hub, and `0` otherwise (paper:
`v_e(k) = min(1, (k b / (θ M)) (a_e + d_{i(e)} 1[i(e) > k]))`).

* `book4`: at a restriction with all unexposed loads below one, the live gates
  and the known pins number at most `(free bits) / cc`.
* `exists_scale4`: the choice of the scale for the circuit.
-/

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped Classical

noncomputable section

variable {b B d : ℕ}

namespace Thm2

/-- Hubs in layer 1 only. -/
def HubOf (Hs : Finset ℕ) : ℕ → Finset ℕ := fun j => if j = 1 then Hs else ∅

/-- The reach term of a pin position. -/
def dterm (C : Circuit b B d) (Hs : Finset ℕ) (e : PinIx C) : ℕ :=
  if (e.1 : ℕ) = 1 ∧ (e.2.1 : ℕ) ∉ Hs then degTo C 1 e.2.1 else 0

/-- The price of a pin position. -/
def priceA (C : Circuit b B d) (Hs : Finset ℕ) (cc : ℝ) (e : PinIx C) : ℝ :=
  if e.src ≠ none then min 1 (cc * (1 + dterm C Hs e)) else 0

theorem priceA_nonneg (C : Circuit b B d) (Hs : Finset ℕ) {cc : ℝ} (hcc : 0 ≤ cc)
    (e : PinIx C) : 0 ≤ priceA C Hs cc e := by
  unfold priceA
  split_ifs
  · exact le_min zero_le_one (by positivity)
  · exact le_rfl

theorem hubTotal_le (C : Circuit b B 4) (Hs : Finset ℕ) :
    hubTotal C (HubOf Hs) ≤ Hs.card := by
  unfold hubTotal
  have h12 : Finset.Ico 1 (4 - 1) = {1, 2} := by decide
  rw [h12, Finset.sum_pair (by norm_num)]
  simp only [HubOf]
  simp only [↓reduceIte, OfNat.ofNat_ne_one, Finset.filter_empty, Finset.card_empty, add_zero]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- The known pins: the live wires, and all wires out of the known gates of
layer 1, each of which is a non-hub entered by a live wire. -/
theorem knownTotal_le_sum (C : Circuit b B 4) (hC : C.WF) (Hs : Finset ℕ) (π : PA b B)
    (R : Finset (Fin B)) :
    knownTotal C (liveGates C π R) (HubOf Hs) ≤
      (liveWires C π R).card + ∑ e ∈ liveWires C π R, dterm C Hs e := by
  have hsub : Finset.Ico 1 3 ⊆ range 4 := by
    intro x hx
    rw [Finset.mem_Ico] at hx
    rw [Finset.mem_range]
    omega
  have hK := Wires4.pin_count_layers C (Finset.Ico 1 3) hsub
    (fun j => Pin.known (knownSrc C (liveGates C π R) (HubOf Hs) j))
  rw [show knownTotal C (liveGates C π R) (HubOf Hs) = _ from hK.symm]
  obtain ⟨G, hG⟩ : ∃ G : Finset ℕ, G = (range (C.width 1)).filter fun g =>
      knownSrc C (liveGates C π R) (HubOf Hs) 2 1 g = true := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ → Finset (PinIx C), ∀ g, D g =
      univ.filter fun e : PinIx C => (e.1 : ℕ) = 2 ∧ ∃ neg, e.pin = Pin.wire 1 g neg :=
    ⟨_, fun _ => rfl⟩
  have hDcard : ∀ g, (D g).card = degTo C 1 g := fun g => by
    rw [hD]
    exact (Wires4.degTo_eq_card C g).symm
  have hex : ∀ g ∈ G, ∃ e : PinIx C, e ∈ liveWires C π R ∧ (e.1 : ℕ) = 1 ∧
      (e.2.1 : ℕ) = g ∧ g ∉ Hs := by
    intro g hg
    rw [hG] at hg
    obtain ⟨hgw, hgk⟩ := Finset.mem_filter.1 hg
    obtain ⟨hnh, e, he1, he2, s, hs, hsrc⟩ :=
      Wires4.known_two_one (Finset.mem_range.1 hgw) hgk
    refine ⟨e, mem_liveWires.2 ⟨s, hs, hsrc⟩, he1, he2, ?_⟩
    simpa [HubOf] using hnh
  have hGsum : ∑ g ∈ G, degTo C 1 g ≤ ∑ e ∈ liveWires C π R, dterm C Hs e := by
    rcases G.eq_empty_or_nonempty with hGe | ⟨g0, hg0⟩
    · rw [hGe, Finset.sum_empty]
      exact Nat.zero_le _
    obtain ⟨e0, -⟩ := hex g0 hg0
    have hne : Nonempty (PinIx C) := ⟨e0⟩
    choose! ch hch using hex
    calc ∑ g ∈ G, degTo C 1 g = ∑ g ∈ G, dterm C Hs (ch g) := by
          refine Finset.sum_congr rfl fun g hg => ?_
          obtain ⟨-, h1, h2, h3⟩ := hch g hg
          unfold dterm
          simp only [h1, h2, h3, not_false_eq_true, and_self, ↓reduceIte]
      _ = ∑ e ∈ G.image ch, dterm C Hs e :=
          (Finset.sum_image (fun g hg g' hg' heq => by
            have h2 := (hch g hg).2.2.1
            have h2' := (hch g' hg').2.2.1
            calc g = ((ch g).2.1 : ℕ) := h2.symm
              _ = ((ch g').2.1 : ℕ) := by rw [heq]
              _ = g' := h2')).symm
      _ ≤ ∑ e ∈ liveWires C π R, dterm C Hs e :=
          Finset.sum_le_sum_of_subset (fun e he => by
            obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 he
            exact (hch g hg).1)
  have hKsub : (univ.filter fun e : PinIx C => (e.1 : ℕ) ∈ Finset.Ico 1 3 ∧
      Pin.known (knownSrc C (liveGates C π R) (HubOf Hs) e.1) e.pin = true) ⊆
      liveWires C π R ∪ G.biUnion D := by
    intro e he
    obtain ⟨-, hj, hk⟩ := Finset.mem_filter.1 he
    rcases Wires4.known_cases hC e hj hk with h | ⟨h2, g, neg, hp, hgw, hgk⟩
    · exact Finset.mem_union_left _ (mem_liveWires.2 h)
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, ?_, ?_⟩)
      · rw [hG]
        exact Finset.mem_filter.2 ⟨Finset.mem_range.2 hgw, hgk⟩
      · rw [hD]
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h2, neg, hp⟩
  calc _ ≤ (liveWires C π R ∪ G.biUnion D).card := Finset.card_le_card hKsub
    _ ≤ (liveWires C π R).card + (G.biUnion D).card := Finset.card_union_le _ _
    _ ≤ (liveWires C π R).card + ∑ g ∈ G, (D g).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
    _ = (liveWires C π R).card + ∑ g ∈ G, degTo C 1 g := by simp only [hDcard]
    _ ≤ _ := Nat.add_le_add_left hGsum _

/-- **Bookkeeping at depth four.** -/
theorem book4 (C : Circuit b B 4) (hC : C.WF) (Hs : Finset ℕ) {cc : ℝ} (hcc : 0 < cc)
    (π : PA b B) (R : Finset (Fin B))
    (hload : ∀ i j, π i j = none → load (wireKills C) (priceA C Hs cc) π i j < 1) :
    ((liveGates C π R).card : ℝ) ≤ ((freeBits π R).card : ℝ) / cc ∧
      (knownTotal C (liveGates C π R) (HubOf Hs) : ℝ) ≤ ((freeBits π R).card : ℝ) / cc := by
  have hnn := priceA_nonneg C Hs hcc.le
  have hprice : ∀ e ∈ liveWires C π R, priceA C Hs cc e = cc * (1 + dterm C Hs e) := by
    intro e he
    have hlt := price_lt_one C (priceA C Hs cc) hnn π R hload he
    obtain ⟨s, -, hsrc⟩ := mem_liveWires.1 he
    unfold priceA at hlt ⊢
    have hs : e.src ≠ none := by rw [hsrc]; exact Option.some_ne_none s
    simp only [ne_eq, hs, not_false_eq_true, ↓reduceIte] at hlt ⊢
    rcases le_total 1 (cc * (1 + (dterm C Hs e : ℝ))) with h | h
    · rw [min_eq_left h] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact min_eq_right h
  have hsum : cc * (((liveWires C π R).card : ℝ) + ((∑ e ∈ liveWires C π R, dterm C Hs e : ℕ) : ℝ))
      ≤ ((freeBits π R).card : ℝ) := by
    have h := live_sum_le C (priceA C Hs cc) hnn π R hload
    rw [Finset.sum_congr rfl hprice, ← Finset.mul_sum, Finset.sum_add_distrib] at h
    simpa using h
  have hdiv : ((liveWires C π R).card : ℝ) + ((∑ e ∈ liveWires C π R, dterm C Hs e : ℕ) : ℝ) ≤
      ((freeBits π R).card : ℝ) / cc := by
    rw [le_div_iff₀ hcc]
    linarith
  have hd0 : (0 : ℝ) ≤ ((∑ e ∈ liveWires C π R, dterm C Hs e : ℕ) : ℝ) := Nat.cast_nonneg _
  constructor
  · have h1 : ((liveGates C π R).card : ℝ) ≤ ((liveWires C π R).card : ℝ) :=
      Nat.cast_le.2 (Wires4.card_live_le C π R)
    linarith
  · have h1 : ((knownTotal C (liveGates C π R) (HubOf Hs) : ℕ) : ℝ) ≤
        (((liveWires C π R).card + ∑ e ∈ liveWires C π R, dterm C Hs e : ℕ) : ℝ) :=
      Nat.cast_le.2 (knownTotal_le_sum C hC Hs π R)
    push_cast at h1 hdiv ⊢
    linarith

/-- **The choice of the scale at depth four.** -/
theorem exists_scale4 (C : Circuit b B 4) (j₀ j₁ : ℕ) (hj : 1 ≤ j₀) (hjj : j₀ ≤ j₁)
    (κ₁ : ℝ) (hκ : 0 ≤ κ₁) :
    ∃ j ∈ Icc j₀ j₁, ∃ Hs : Finset ℕ, Hs.card ≤ 2 ^ j ∧
      ∑ e, priceA C Hs (κ₁ * 2 ^ j) e ≤
        2 / ((j₁ - j₀ + 1 : ℕ) : ℝ) * ((C.outWires 0 : ℝ) * (κ₁ * 2 ^ (j₁ + 1) +
          4 * Real.log (1 + 4 * κ₁ * (reach C 1 : ℝ) / ((j₁ - j₀ + 1 : ℕ) : ℝ)))) := by
  obtain ⟨dest, hdestdef⟩ : ∃ dest : PinIx C → Option ℕ, ∀ e, dest e =
      if (e.1 : ℕ) = 1 then some (e.2.1 : ℕ) else none := ⟨_, fun _ => rfl⟩
  have hdest : ∀ e i, dest e = some i → i < C.width 1 := by
    intro e i h
    rw [hdestdef] at h
    by_cases h1 : (e.1 : ℕ) = 1
    · simp only [h1, ↓reduceIte, Option.some.injEq] at h
      rw [← h]
      exact lt_of_lt_of_eq e.2.1.2 (congrArg C.width h1)
    · simp only [h1, ↓reduceIte, reduceCtorEq] at h
  obtain ⟨rk, hinj, j, hjT, hle⟩ := exists_scale (univ.filter fun e : PinIx C => e.src ≠ none)
    (C.width 1) (degTo C 1) dest hdest j₀ j₁ hj hjj κ₁ hκ
  refine ⟨j, hjT, (range (C.width 1)).filter (fun g => rk g < 2 ^ j), ?_, ?_⟩
  · have h := Finset.card_le_card_of_injOn (s := (range (C.width 1)).filter (fun g => rk g < 2 ^ j))
      (t := range (2 ^ j)) rk
      (fun g hg => Finset.mem_coe.2 (Finset.mem_range.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hg)).2))
      (hinj.mono (fun x hx => Finset.mem_coe.2
        (Finset.filter_subset _ _ (Finset.mem_coe.1 hx))))
    rwa [Finset.card_range] at h
  · rw [Wires4.card_src] at hle
    refine le_trans (le_of_eq ?_) hle
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    unfold priceA
    have hdt : ((dterm C ((range (C.width 1)).filter (fun g => rk g < 2 ^ j)) e : ℕ) : ℝ) =
        dT (degTo C 1) rk j (dest e) := by
      rw [hdestdef]
      unfold dterm
      by_cases h1 : (e.1 : ℕ) = 1
      · have hw : (e.2.1 : ℕ) < C.width 1 := lt_of_lt_of_eq e.2.1.2 (congrArg C.width h1)
        simp only [h1, ↓reduceIte, true_and, Finset.mem_filter, Finset.mem_range, hw, not_lt]
        show _ = (if 2 ^ j ≤ rk (e.2.1 : ℕ) then ((degTo C 1 (e.2.1 : ℕ) : ℕ) : ℝ) else 0)
        split_ifs <;> simp
      · simp only [h1, false_and, ↓reduceIte, Nat.cast_zero]
        rfl
    rw [hdt]

end Thm2

end

end SelectiveLookup
