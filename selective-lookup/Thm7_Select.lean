module

public import Thm7_Petal
public import Thm7_Good2
public import Wires4

/-!
# Theorem 7: the sunflower selector at depth four

Paper, "Sunflowers at depth four" and "Fractional output budgets". Every bottom
wire costs `1 / d₀` (`price7`), so an unmarked free bit has fewer than `d₀`
surviving bottom wires. Gates of layer 1 with between `T` and `lo` wires to
later layers are *expensive* (`expG`; gates above `lo` are band or hub gates and
are treated separately). For a bit, `dest` is the set of expensive gates
receiving one of its surviving bottom wires (at most `d₀` of them).

For every kept row the selector takes a sunflower of `Np` eligible (unmarked
free) bits among the destination sets (`sfData`, Erdős–Rado), samples the
expensive gates by a deterministic choice of `f : expG → Fin (Q + 1)`
(`exists_sample`, averaging), and keeps `u₀` bits whose petals are sampled
(`chOf`); rows with fewer than `u₀` sampled petals are dropped. Everything is a
function of the first-stage transcript `(φ, pinPA φ X, keptRows)`, so the
selection is congruent (`sel7_congr`).

Main facts: `sel7_sub` (`SelSub`), `sel7_congr` (`SelCongr`), `sel7_row`
(`SelRow2 u₀`), `sel7_drop` (few dropped rows), `card_hubS_le` (few sampled
gates), `dest_subset_of_sel` (every destination of a selected bit is a core gate
of its row or sampled), `card_core_le` (cores have at most `d₀` gates).
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Thm7

variable {b B d r : ℕ}

/-! ## Prices and destinations -/

/-- Every bottom wire costs `1 / d₀`. -/
def price7 (C : Circuit b B d) (d₀ : ℕ) (e : PinIx C) : ℝ :=
  if e.src = none then 0 else 1 / (d₀ : ℝ)

theorem price7_nonneg (C : Circuit b B d) (d₀ : ℕ) (e : PinIx C) : 0 ≤ price7 C d₀ e := by
  unfold price7; split_ifs <;> positivity

theorem sum_price7 (C : Circuit b B d) (d₀ : ℕ) :
    ∑ e, price7 C d₀ e = (C.outWires 0 : ℝ) / d₀ := by
  rw [← Wires4.card_src C]
  unfold price7
  rw [← Finset.sum_filter_not_add_sum_filter (s := univ) (p := fun e : PinIx C => e.src = none)]
  rw [Finset.sum_ite_of_true (fun e he => (Finset.mem_filter.1 he).2),
    Finset.sum_ite_of_false (fun e he => (Finset.mem_filter.1 he).2)]
  simp only [sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one_div]

/-- The expensive gates of layer 1. -/
def expG (C : Circuit b B d) (T lo : ℕ) : Finset ℕ :=
  (range (C.width 1)).filter fun g => T ≤ degTo C 1 g ∧ degTo C 1 g < lo

/-- The expensive gates receiving a surviving bottom wire touched by the bit `(i, j)`. -/
def dest (C : Circuit b B d) (T lo : ℕ) (π₀ : PA b B) (i : Fin B) (j : Fin b) :
    Finset ↥(expG C T lo) :=
  univ.filter fun g => ∃ e : PinIx C, (e.1 : ℕ) = 1 ∧ (e.2.1 : ℕ) = g.1 ∧ e.src ≠ none ∧
    survives (wireKills C) π₀ e ∧ touches (wireKills C) e i j

/-- The eligible bits of a row: free after the first pins and unmarked. -/
def elig (C : Circuit b B d) (d₀ : ℕ) (φ : Addr b B) (π₀ : PA b B) (i : Fin B) :
    Finset (Fin b) :=
  univ.filter fun j => φ i j = true ∧ load (wireKills C) (price7 C d₀) π₀ i j < 1

/-- An unmarked bit has at most `d₀` destinations. -/
theorem card_dest_le (C : Circuit b B d) (T lo d₀ : ℕ) (hd₀ : 0 < d₀) (π₀ : PA b B)
    (i : Fin B) (j : Fin b) (hl : load (wireKills C) (price7 C d₀) π₀ i j < 1) :
    (dest C T lo π₀ i j).card ≤ d₀ := by
  set W := univ.filter fun e : PinIx C =>
    survives (wireKills C) π₀ e ∧ touches (wireKills C) e i j ∧ e.src ≠ none with hW
  have hd : (0 : ℝ) < d₀ := by exact_mod_cast hd₀
  have hWl : (W.card : ℝ) / d₀ ≤ load (wireKills C) (price7 C d₀) π₀ i j := by
    unfold load
    calc (W.card : ℝ) / d₀ = ∑ _e ∈ W, (1 / (d₀ : ℝ)) := by
          rw [sum_const, nsmul_eq_mul, mul_one_div]
      _ = ∑ e ∈ W, price7 C d₀ e := Finset.sum_congr rfl fun e he => by
          simp [price7, (Finset.mem_filter.1 he).2.2.2]
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun e _ _ => price7_nonneg C d₀ e
          intro e he
          have := (Finset.mem_filter.1 he).2
          exact Finset.mem_filter.2 ⟨mem_univ _, this.1, this.2.1⟩
  have hWc : W.card < d₀ := by
    have h1 : (W.card : ℝ) / d₀ < 1 := hWl.trans_lt hl
    rw [div_lt_one hd] at h1
    exact_mod_cast h1
  have hsub : (dest C T lo π₀ i j).map (Function.Embedding.subtype _) ⊆
      W.image fun e => (e.2.1 : ℕ) := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
    obtain ⟨e, -, he2, he3, he4, he5⟩ := (Finset.mem_filter.1 hg').2
    exact Finset.mem_image.2 ⟨e, Finset.mem_filter.2 ⟨mem_univ _, he4, he5, he3⟩, he2⟩
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [Finset.card_map] at this
  omega

/-! ## Sunflowers, samples and picks -/

/-- A sunflower of `Np` indices of `E` for the sets `D`, with its core. -/
def sfData {α : Type*} (Np : ℕ) (D : Fin b → Finset α) (E : Finset (Fin b)) :
    Finset (Fin b) × Finset α :=
  if h : ∃ p : Finset (Fin b) × Finset α, p.1 ⊆ E ∧ p.1.card = Np ∧ IsSunflower D p.1 p.2 then
    Classical.choose h
  else (∅, ∅)

theorem sfData_sub {α : Type*} (Np : ℕ) (D : Fin b → Finset α) (E : Finset (Fin b)) :
    (sfData Np D E).1 ⊆ E := by
  unfold sfData
  split_ifs with h
  · exact (Classical.choose_spec h).1
  · exact empty_subset _

theorem sfData_spec {α : Type*} (Np l : ℕ) (D : Fin b → Finset α) (E : Finset (Fin b))
    (hl : ∀ j ∈ E, (D j).card ≤ l) (hE : l.factorial * Np ^ (l + 1) < E.card) :
    (sfData Np D E).1.card = Np ∧ IsSunflower D (sfData Np D E).1 (sfData Np D E).2 := by
  have hex : ∃ p : Finset (Fin b) × Finset α, p.1 ⊆ E ∧ p.1.card = Np ∧
      IsSunflower D p.1 p.2 := by
    obtain ⟨I, hI, hc, K, hK⟩ := sunflower Np l D E hl hE
    exact ⟨(I, K), hI, hc, hK⟩
  unfold sfData
  split_ifs
  exact ⟨(Classical.choose_spec hex).2.1, (Classical.choose_spec hex).2.2⟩

/-- The petals of a sunflower are pairwise disjoint. -/
theorem pairDisj_petals {α : Type*} (D : Fin b → Finset α) (I : Finset (Fin b)) (K : Finset α)
    (h : IsSunflower D I K) : PairDisj (fun j => D j \ K) I := by
  intro j hj j' hj' hne
  rw [Finset.disjoint_left]
  intro x hx hx'
  have h1 := h j hj j' hj' hne
  have : x ∈ D j ∩ D j' := Finset.mem_inter.2 ⟨(Finset.mem_sdiff.1 hx).1, (Finset.mem_sdiff.1 hx').1⟩
  rw [h1] at this
  exact (Finset.mem_sdiff.1 hx).2 this

/-- The core of a sunflower with at least two petals lies in every set. -/
theorem core_subset {α : Type*} (D : Fin b → Finset α) (I : Finset (Fin b)) (K : Finset α)
    (h : IsSunflower D I K) (hI : 2 ≤ I.card) : ∃ j ∈ I, K ⊆ D j := by
  obtain ⟨j, hj, j', hj', hne⟩ := Finset.one_lt_card.1 (by omega : 1 < I.card)
  exact ⟨j, hj, by rw [← h j hj j' hj' hne]; exact Finset.inter_subset_left⟩

/-- The deterministic sample. -/
def smp {α : Type*} [Fintype α] (Q : ℕ) (K : Finset (Fin B)) (I : Fin B → Finset (Fin b))
    (P : Fin B → Fin b → Finset α) (u₀ : ℕ) (F : ℝ) : α → Fin (Q + 1) :=
  if h : ∃ f : α → Fin (Q + 1), ((univ.filter fun x => f x = 0).card : ℝ) ≤
      2 * (Fintype.card α / Fintype.card (Fin (Q + 1))) ∧
      ((K.filter fun ρ => (goodPetals 0 (P ρ) (I ρ) f).card < u₀).card : ℝ) ≤ 2 * (K.card * F)
  then Classical.choose h else fun _ => 0

theorem smp_spec {α : Type*} [Fintype α] (Q : ℕ) (K : Finset (Fin B))
    (I : Fin B → Finset (Fin b)) (P : Fin B → Fin b → Finset α) (l u₀ : ℕ) (hu : 1 ≤ u₀)
    (hpd : ∀ ρ ∈ K, PairDisj (P ρ) (I ρ)) (hl : ∀ ρ ∈ K, ∀ j ∈ I ρ, (P ρ j).card ≤ l)
    (huI : ∀ ρ ∈ K, u₀ ≤ (I ρ).card) {F : ℝ} (hF0 : 0 ≤ F)
    (hF : ∀ ρ ∈ K, ((I ρ).card : ℝ) ^ u₀ *
      (1 - (1 / (Fintype.card (Fin (Q + 1)) : ℝ)) ^ l) ^ ((I ρ).card + 1 - u₀) ≤ F) :
    ((univ.filter fun x => smp Q K I P u₀ F x = 0).card : ℝ) ≤
        2 * (Fintype.card α / (Q + 1 : ℕ)) ∧
      ((K.filter fun ρ => (goodPetals 0 (P ρ) (I ρ) (smp Q K I P u₀ F)).card < u₀).card : ℝ) ≤
        2 * (K.card * F) := by
  have hex := exists_sample (β := Fin (Q + 1)) 0 K I P l u₀ hu hpd hl huI hF0 hF
  unfold smp
  split_ifs with h
  · have := Classical.choose_spec h
    convert this using 4
    simp
  · refine absurd ?_ h
    obtain ⟨f, h1, h2⟩ := hex
    exact ⟨f, by convert h1 using 4, by convert h2 using 6⟩

/-- `u₀` elements of `G`, if there are that many. -/
def pick (u₀ : ℕ) (G : Finset (Fin b)) : Finset (Fin b) :=
  if h : ∃ J ⊆ G, J.card = u₀ then Classical.choose h else ∅

theorem pick_spec (u₀ : ℕ) (G : Finset (Fin b)) (h : ∃ J ⊆ G, J.card = u₀) :
    pick u₀ G ⊆ G ∧ (pick u₀ G).card = u₀ := by
  unfold pick
  simp only [h, ↓reduceDIte]
  exact Classical.choose_spec h

theorem pick_of_not (u₀ : ℕ) (G : Finset (Fin b)) (h : ¬ ∃ J ⊆ G, J.card = u₀) :
    pick u₀ G = ∅ := by
  unfold pick
  simp only [h, ↓reduceDIte]

theorem pick_sub (u₀ : ℕ) (G : Finset (Fin b)) : pick u₀ G ⊆ G := by
  by_cases h : ∃ J ⊆ G, J.card = u₀
  · exact (pick_spec u₀ G h).1
  · rw [pick_of_not u₀ G h]; exact empty_subset _

theorem card_pick_of_nonempty (u₀ : ℕ) (G : Finset (Fin b)) (h : (pick u₀ G).Nonempty) :
    (pick u₀ G).card = u₀ := by
  by_cases h' : ∃ J ⊆ G, J.card = u₀
  · exact (pick_spec u₀ G h').2
  · rw [pick_of_not u₀ G h'] at h; exact absurd h (by simp)

theorem pick_nonempty (u₀ : ℕ) (hu : 1 ≤ u₀) (G : Finset (Fin b)) (hG : u₀ ≤ G.card) :
    (pick u₀ G).Nonempty := by
  have hex : ∃ J ⊆ G, J.card = u₀ := exists_subset_card_eq hG
  rw [← Finset.card_pos, (pick_spec u₀ G hex).2]
  omega

/-! ## The selector -/

/-- Parameters of the selector. -/
structure SelPar where
  /-- Price threshold: every bottom wire costs `1 / d₀`. -/
  d₀ : ℕ
  /-- Expensive gates have degree at least `T` ... -/
  T : ℕ
  /-- ... and less than `lo`. -/
  lo : ℕ
  /-- Number of petals of each sunflower. -/
  Np : ℕ
  /-- Number of selected bits per row. -/
  u₀ : ℕ
  /-- Sampling probability `1 / (Q + 1)`. -/
  Q : ℕ
  /-- Bound on the failure probability of a row. -/
  F : ℝ

variable (C : Circuit b B d) (p : SelPar)

/-- The sunflower of row `i`. -/
def sfOf (φ : Addr b B) (π₀ : PA b B) (i : Fin B) : Finset (Fin b) × Finset ↥(expG C p.T p.lo) :=
  sfData p.Np (dest C p.T p.lo π₀ i) (elig C p.d₀ φ π₀ i)

/-- The petals of row `i`. -/
def petOf (φ : Addr b B) (π₀ : PA b B) (i : Fin B) (j : Fin b) : Finset ↥(expG C p.T p.lo) :=
  dest C p.T p.lo π₀ i j \ (sfOf C p φ π₀ i).2

/-- The sample. -/
def smpOf (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : ↥(expG C p.T p.lo) → Fin (p.Q + 1) :=
  smp p.Q K (fun i => (sfOf C p φ π₀ i).1) (petOf C p φ π₀) p.u₀ p.F

/-- The chosen bits of row `i`. -/
def chOf (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) (i : Fin B) : Finset (Fin b) :=
  pick p.u₀ (goodPetals 0 (petOf C p φ π₀ i) (sfOf C p φ π₀ i).1 (smpOf C p φ π₀ K))

/-- The selection from the first-stage data. -/
def selFn (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : Finset (Fin B × Fin b) :=
  univ.filter fun ij => ij.1 ∈ K ∧ ij.2 ∈ chOf C p φ π₀ K ij.1

/-- The sampled gates (as gate indices of layer 1). -/
def hubS (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : Finset ℕ :=
  (univ.filter fun g => smpOf C p φ π₀ K g = 0).map (Function.Embedding.subtype _)

/-- The cores of the rows of `K` (as gate indices of layer 1). -/
def coreS (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : Finset ℕ :=
  K.biUnion fun i => (sfOf C p φ π₀ i).2.map (Function.Embedding.subtype _)

/-- **The selector.** -/
def sel7 (u v : ℕ) : Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b) :=
  fun ω φ X => selFn C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.d₀) u v ω φ X)

theorem mem_selFn {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)} {ij : Fin B × Fin b} :
    ij ∈ selFn C p φ π₀ K ↔ ij.1 ∈ K ∧ ij.2 ∈ chOf C p φ π₀ K ij.1 := by
  unfold selFn; simp

theorem sel7_congr (u v : ℕ) : SelCongr (sel7 (r := r) C p u v) := by
  intro ω φ X X' h
  unfold sel7
  rw [pinPA_congr h, keptRows_congr (wireKills C) (price7 C p.d₀) u v ω h]

theorem chOf_sub_elig (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) (i : Fin B) :
    chOf C p φ π₀ K i ⊆ elig C p.d₀ φ π₀ i := by
  refine (pick_sub _ _).trans ?_
  refine (goodPetals_subset _ _ _ _).trans ?_
  exact sfData_sub _ _ _

theorem sel7_sub (u v : ℕ) :
    SelSub (wireKills C) (price7 C p.d₀) u v (sel7 (r := r) C p u v) := by
  intro ω φ X ij hij
  unfold sel7 at hij
  rw [mem_selFn] at hij
  have he := Finset.mem_filter.1 (chOf_sub_elig C p _ _ _ _ hij.2)
  rw [mem_freeOf5]
  refine ⟨hij.1, he.2.1, fun hm => ?_⟩
  rw [mem_marks] at hm
  linarith [hm.2, he.2.2]

theorem sel7_row (u v : ℕ) : SelRow2 p.u₀ (sel7 (r := r) C p u v) := by
  intro ω φ X i hi
  unfold freeRows at hi
  obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hi
  have hij' := (mem_selFn C p).1 hij
  have hne : (chOf C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.d₀) u v ω φ X)
      ij.1).Nonempty := ⟨ij.2, hij'.2⟩
  have hc := card_pick_of_nonempty _ _ hne
  unfold sel7
  have : (univ.filter fun j : Fin b => (ij.1, j) ∈ selFn C p φ (pinPA φ X)
      (keptRows (wireKills C) (price7 C p.d₀) u v ω φ X)) =
      chOf C p φ (pinPA φ X) (keptRows (wireKills C) (price7 C p.d₀) u v ω φ X) ij.1 := by
    ext j
    simp only [Finset.mem_filter, mem_univ, true_and, mem_selFn]
    exact ⟨fun h => h.2, fun h => ⟨hij'.1, h⟩⟩
  rw [this]
  unfold chOf at hc ⊢
  rw [hc]

/-- Every destination of a selected bit is a core gate of its row or sampled. -/
theorem dest_subset_of_sel {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    {ij : Fin B × Fin b} (h : ij ∈ selFn C p φ π₀ K) :
    dest C p.T p.lo π₀ ij.1 ij.2 ⊆
      (sfOf C p φ π₀ ij.1).2 ∪ univ.filter fun g => smpOf C p φ π₀ K g = 0 := by
  have h' := (mem_selFn C p).1 h
  have hg := pick_sub _ _ h'.2
  have hall := (mem_goodPetals.1 hg).2
  intro g hgd
  by_cases hc : g ∈ (sfOf C p φ π₀ ij.1).2
  · exact Finset.mem_union_left _ hc
  · refine Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_univ _, hall g ?_⟩)
    unfold petOf
    exact Finset.mem_sdiff.2 ⟨hgd, hc⟩

/-! ## Quantitative facts under the parameter conditions -/

/-- The conditions on the first stage under which the sunflowers exist. -/
structure SelOK (φ : Addr b B) (π₀ : PA b B) (K : Finset (Fin B)) : Prop where
  hd₀ : 0 < p.d₀
  hu : 1 ≤ p.u₀
  hNp : 2 ≤ p.Np
  huNp : p.u₀ ≤ p.Np
  hF0 : 0 ≤ p.F
  hF : (p.Np : ℝ) ^ p.u₀ * (1 - (1 / ((p.Q + 1 : ℕ) : ℝ)) ^ p.d₀) ^ (p.Np + 1 - p.u₀) ≤ p.F
  helig : ∀ i ∈ K, p.d₀.factorial * p.Np ^ (p.d₀ + 1) < (elig C p.d₀ φ π₀ i).card

theorem sfOf_spec {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)} (hok : SelOK C p φ π₀ K)
    {i : Fin B} (hi : i ∈ K) :
    (sfOf C p φ π₀ i).1.card = p.Np ∧
      IsSunflower (dest C p.T p.lo π₀ i) (sfOf C p φ π₀ i).1 (sfOf C p φ π₀ i).2 :=
  sfData_spec p.Np p.d₀ _ _ (fun j hj => card_dest_le C p.T p.lo p.d₀ hok.hd₀ π₀ i j
    (Finset.mem_filter.1 hj).2.2) (hok.helig i hi)

theorem smpOf_spec {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)} (hok : SelOK C p φ π₀ K) :
    ((univ.filter fun x => smpOf C p φ π₀ K x = 0).card : ℝ) ≤
        2 * ((expG C p.T p.lo).card / (p.Q + 1 : ℕ)) ∧
      ((K.filter fun ρ => (goodPetals 0 (petOf C p φ π₀ ρ) (sfOf C p φ π₀ ρ).1
        (smpOf C p φ π₀ K)).card < p.u₀).card : ℝ) ≤ 2 * (K.card * p.F) := by
  have h := smp_spec (B := B) p.Q K (fun i => (sfOf C p φ π₀ i).1) (petOf C p φ π₀) p.d₀ p.u₀
    hok.hu
    (fun ρ hρ => by
      unfold petOf
      convert pairDisj_petals _ _ _ (sfOf_spec C p hok hρ).2)
    (fun ρ hρ j hj => (Finset.card_le_card Finset.sdiff_subset).trans
      (card_dest_le C p.T p.lo p.d₀ hok.hd₀ π₀ ρ j
        (Finset.mem_filter.1 (sfData_sub _ _ _ hj)).2.2))
    (fun ρ hρ => by rw [(sfOf_spec C p hok hρ).1]; exact hok.huNp) hok.hF0
    (fun ρ hρ => by rw [(sfOf_spec C p hok hρ).1, Fintype.card_fin]; exact_mod_cast hok.hF)
  rw [Fintype.card_coe] at h
  exact h

/-- Few sampled gates. -/
theorem card_hubS_le {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    (hok : SelOK C p φ π₀ K) :
    ((hubS C p φ π₀ K).card : ℝ) ≤ 2 * ((expG C p.T p.lo).card / (p.Q + 1 : ℕ)) := by
  unfold hubS
  rw [Finset.card_map]
  exact (smpOf_spec C p hok).1

/-- Few dropped rows. -/
theorem card_drop_le {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    (hok : SelOK C p φ π₀ K) :
    2 * ((K.card : ℝ) - (freeRows (selFn C p φ π₀ K)).card) ≤ 4 * p.F * K.card := by
  have hsub : K \ freeRows (selFn C p φ π₀ K) ⊆ K.filter fun ρ =>
      (goodPetals 0 (petOf C p φ π₀ ρ) (sfOf C p φ π₀ ρ).1 (smpOf C p φ π₀ K)).card < p.u₀ := by
    intro i hi
    obtain ⟨hiK, hiF⟩ := Finset.mem_sdiff.1 hi
    refine Finset.mem_filter.2 ⟨hiK, lt_of_not_ge fun hc => hiF ?_⟩
    obtain ⟨j, hj⟩ := pick_nonempty _ hok.hu _ hc
    exact Finset.mem_image.2 ⟨(i, j), (mem_selFn C p).2 ⟨hiK, hj⟩, rfl⟩
  have hFK : freeRows (selFn C p φ π₀ K) ⊆ K := by
    intro i hi
    obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hi
    exact ((mem_selFn C p).1 hij).1
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset hFK] at h1
  have h2 := (smpOf_spec C p hok).2
  have h3 : ((K.card - (freeRows (selFn C p φ π₀ K)).card : ℕ) : ℝ) =
      (K.card : ℝ) - (freeRows (selFn C p φ π₀ K)).card := by
    rw [Nat.cast_sub (Finset.card_le_card hFK)]
  have h4 : ((K.card - (freeRows (selFn C p φ π₀ K)).card : ℕ) : ℝ) ≤ 2 * (K.card * p.F) :=
    (Nat.cast_le.2 h1).trans h2
  rw [h3] at h4
  linarith

/-- Each core has at most `d₀` gates. -/
theorem card_core_le {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    (hok : SelOK C p φ π₀ K) {i : Fin B} (hi : i ∈ K) :
    (sfOf C p φ π₀ i).2.card ≤ p.d₀ := by
  obtain ⟨hc, hs⟩ := sfOf_spec C p hok hi
  obtain ⟨j, hj, hK⟩ := core_subset _ _ _ hs (by rw [hc]; exact hok.hNp)
  exact (Finset.card_le_card hK).trans (card_dest_le C p.T p.lo p.d₀ hok.hd₀ π₀ i j
    (Finset.mem_filter.1 (sfData_sub _ _ _ hj)).2.2)

/-- All cores together have at most `d₀ |K|` gates. -/
theorem card_coreS_le {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    (hok : SelOK C p φ π₀ K) : (coreS C p φ π₀ K).card ≤ p.d₀ * K.card := by
  unfold coreS
  refine card_biUnion_le.trans ?_
  calc ∑ i ∈ K, ((sfOf C p φ π₀ i).2.map (Function.Embedding.subtype _)).card
      ≤ ∑ _i ∈ K, p.d₀ := Finset.sum_le_sum fun i hi => by
        rw [Finset.card_map]; exact card_core_le C p hok hi
    _ = p.d₀ * K.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- A destination of a selected bit is in a core of `K` or sampled (as gate indices). -/
theorem dest_mem_of_sel {φ : Addr b B} {π₀ : PA b B} {K : Finset (Fin B)}
    {ij : Fin B × Fin b} (h : ij ∈ selFn C p φ π₀ K) {g : ↥(expG C p.T p.lo)}
    (hg : g ∈ dest C p.T p.lo π₀ ij.1 ij.2) :
    g.1 ∈ coreS C p φ π₀ K ∨ g.1 ∈ hubS C p φ π₀ K := by
  rcases Finset.mem_union.1 (dest_subset_of_sel C p h hg) with h1 | h1
  · left
    unfold coreS
    exact Finset.mem_biUnion.2 ⟨ij.1, ((mem_selFn C p).1 h).1,
      Finset.mem_map.2 ⟨g, h1, rfl⟩⟩
  · right
    unfold hubS
    exact Finset.mem_map.2 ⟨g, h1, rfl⟩

end Thm7

end

end SelectiveLookup
