module

public import Thm7_Core4F
public import Depth5Core

/-!
# Theorem 7 (iv): the depth-five restriction before the choice of parameters

Paper, "Fractional output budgets", unrestricted depth five. No sunflower is
needed: every bottom wire costs `1 / d₀` and every bottom wire into a medium
gate of layer 1 (the band `[lo, hi)`) costs one more (`price5F`), and the
selector keeps the first `u₀` eligible bits of every kept row (`sel5F`). The
depth-five bookkeeping is that of Theorem 1 (`Wires5.knownTotal_le_card`, valid
since `price5F ≥ price4`), with at most `d₀ |F|` live bottom wires
(`live_wires_le7`, since `price5F ≥ price7`).

`core5F` bounds the sketch term by the exceptional probabilities plus the bound
on a good cube.
-/

set_option autoImplicit false

@[expose] public section

namespace SelectiveLookup

open Finset
open scoped BigOperators Classical

noncomputable section

namespace Thm7

variable {b B d r : ℕ}

/-- Depth-five prices for (iv). -/
def price5F (C : Circuit b B d) (d₀ lo hi : ℕ) (e : PinIx C) : ℝ :=
  price4 C lo hi e + price7 C d₀ e

theorem price4_nonneg' (C : Circuit b B d) (lo hi : ℕ) (e : PinIx C) : 0 ≤ price4 C lo hi e := by
  unfold price4
  split
  · exact le_rfl
  · split_ifs <;> positivity

theorem price5F_nonneg (C : Circuit b B d) (d₀ lo hi : ℕ) (e : PinIx C) :
    0 ≤ price5F C d₀ lo hi e :=
  add_nonneg (price4_nonneg' C lo hi e) (price7_nonneg C d₀ e)

theorem load_le_of_price_le {J : Type*} [Fintype J] (kills : J → Fin B → Fin b → Bool → Prop)
    (price price' : J → ℝ) (h : ∀ e, price e ≤ price' e) (π : PA b B) (i : Fin B) (j : Fin b) :
    load kills price π i j ≤ load kills price' π i j := by
  unfold load
  exact Finset.sum_le_sum fun e _ => h e

theorem sum_price5F_le (C : Circuit b B d) (d₀ lo hi : ℕ) :
    ∑ e, price5F C d₀ lo hi e ≤
      (medWires C lo hi : ℝ) + (C.outWires 0 : ℝ) / (b : ℝ) ^ 2 + (C.outWires 0 : ℝ) / d₀ := by
  unfold price5F
  rw [Finset.sum_add_distrib, sum_price7]
  linarith [Wires4.sum_price4_le C lo hi]

/-- The eligible bits of a row. -/
def elig5 (C : Circuit b B d) (d₀ lo hi : ℕ) (φ : Addr b B) (π₀ : PA b B) (i : Fin B) :
    Finset (Fin b) :=
  univ.filter fun j => φ i j = true ∧ load (wireKills C) (price5F C d₀ lo hi) π₀ i j < 1

/-- **The selector of (iv)**: `u₀` eligible bits of every kept row. -/
def sel5F (C : Circuit b B d) (d₀ lo hi u₀ u v : ℕ) :
    Sel r B → Addr b B → Addr b B → Finset (Fin B × Fin b) :=
  fun ω φ X => univ.filter fun ij =>
    ij.1 ∈ keptRows (wireKills C) (price5F C d₀ lo hi) u v ω φ X ∧
      ij.2 ∈ pick u₀ (elig5 C d₀ lo hi φ (pinPA φ X) ij.1)

variable (C : Circuit b B d) (d₀ lo hi u₀ u v : ℕ)

theorem mem_sel5F {ω : Sel r B} {φ X : Addr b B} {ij : Fin B × Fin b} :
    ij ∈ sel5F C d₀ lo hi u₀ u v ω φ X ↔
      ij.1 ∈ keptRows (wireKills C) (price5F C d₀ lo hi) u v ω φ X ∧
        ij.2 ∈ pick u₀ (elig5 C d₀ lo hi φ (pinPA φ X) ij.1) := by
  unfold sel5F; simp

theorem sel5F_congr : SelCongr (sel5F (r := r) C d₀ lo hi u₀ u v) := by
  intro ω φ X X' h
  unfold sel5F
  rw [pinPA_congr h, keptRows_congr (wireKills C) (price5F C d₀ lo hi) u v ω h]

theorem sel5F_sub :
    SelSub (wireKills C) (price5F C d₀ lo hi) u v (sel5F (r := r) C d₀ lo hi u₀ u v) := by
  intro ω φ X ij hij
  rw [mem_sel5F] at hij
  have he := Finset.mem_filter.1 (pick_sub _ _ hij.2)
  rw [mem_freeOf5]
  refine ⟨hij.1, he.2.1, fun hm => ?_⟩
  rw [mem_marks] at hm
  linarith [hm.2, he.2.2]

theorem card_elig5_of_kept (ω : Sel r B) (φ X : Addr b B) {i : Fin B}
    (hi' : i ∈ keptRows (wireKills C) (price5F C d₀ lo hi) u v ω φ X) :
    u ≤ (elig5 C d₀ lo hi φ (pinPA φ X) i).card := by
  refine (le_card_free_of_kept (wireKills C) (price5F C d₀ lo hi) hi').trans
    (Finset.card_le_card ?_)
  intro j hj
  have h := (mem_freeOf5 (wireKills C) (price5F C d₀ lo hi)).1 (Finset.mem_filter.1 hj).2
  refine Finset.mem_filter.2 ⟨mem_univ _, h.2.1, lt_of_not_ge fun hc => h.2.2 ?_⟩
  exact (mem_marks (wireKills C) (price5F C d₀ lo hi)).2 ⟨h.2.1, hc⟩

theorem filter_sel5F (ω : Sel r B) (φ X : Addr b B) {i : Fin B}
    (hi' : i ∈ keptRows (wireKills C) (price5F C d₀ lo hi) u v ω φ X) :
    (univ.filter fun j : Fin b => (i, j) ∈ sel5F C d₀ lo hi u₀ u v ω φ X) =
      pick u₀ (elig5 C d₀ lo hi φ (pinPA φ X) i) := by
  ext j
  simp only [Finset.mem_filter, mem_univ, true_and, mem_sel5F]
  exact ⟨fun h => h.2, fun h => ⟨hi', h⟩⟩

theorem sel5F_row (hu0 : 1 ≤ u₀) (hu0u : u₀ ≤ u) :
    SelRow2 u₀ (sel5F (r := r) C d₀ lo hi u₀ u v) := by
  intro ω φ X i hi'
  have hK := freeRows_sel_subset (wireKills C) (price5F C d₀ lo hi) (sel5F C d₀ lo hi u₀ u v)
    (sel5F_sub C d₀ lo hi u₀ u v) ω φ X hi'
  rw [filter_sel5F C d₀ lo hi u₀ u v ω φ X hK,
    card_pick_of_nonempty _ _ (pick_nonempty u₀ hu0 _
      (hu0u.trans (card_elig5_of_kept C d₀ lo hi u v ω φ X hK)))]

theorem freeRows_sel5F (hu0 : 1 ≤ u₀) (hu0u : u₀ ≤ u) (ω : Sel r B) (φ X : Addr b B) :
    freeRows (sel5F C d₀ lo hi u₀ u v ω φ X) =
      keptRows (wireKills C) (price5F C d₀ lo hi) u v ω φ X := by
  refine Finset.Subset.antisymm (freeRows_sel_subset (wireKills C) (price5F C d₀ lo hi)
    (sel5F C d₀ lo hi u₀ u v) (sel5F_sub C d₀ lo hi u₀ u v) ω φ X) fun i hi' => ?_
  obtain ⟨j, hj⟩ := pick_nonempty u₀ hu0 _
    (hu0u.trans (card_elig5_of_kept C d₀ lo hi u v ω φ X hi'))
  unfold freeRows
  exact Finset.mem_image.2 ⟨(i, j), (mem_sel5F C d₀ lo hi u₀ u v).2 ⟨hi', hj⟩, rfl⟩

theorem card_sel5F_le (ω : Sel r B) (φ X : Addr b B) :
    (sel5F C d₀ lo hi u₀ u v ω φ X).card ≤
      u₀ * (freeRows (sel5F C d₀ lo hi u₀ u v ω φ X)).card := by
  set F := sel5F C d₀ lo hi u₀ u v ω φ X
  have hsub : F ⊆ (freeRows F).biUnion fun i =>
      (pick u₀ (elig5 C d₀ lo hi φ (pinPA φ X) i)).image fun j => (i, j) := by
    intro ij hij
    refine Finset.mem_biUnion.2 ⟨ij.1, Finset.mem_image.2 ⟨ij, hij, rfl⟩, ?_⟩
    exact Finset.mem_image.2 ⟨ij.2, ((mem_sel5F C d₀ lo hi u₀ u v).1 hij).2, rfl⟩
  refine (Finset.card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ i ∈ freeRows F, ((pick u₀ (elig5 C d₀ lo hi φ (pinPA φ X) i)).image
        fun j => (i, j)).card
      ≤ ∑ _i ∈ freeRows F, u₀ := Finset.sum_le_sum fun i hi' => by
        refine Finset.card_image_le.trans (le_of_eq (card_pick_of_nonempty _ _ ?_))
        obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.1 hi'
        exact ⟨ij.2, ((mem_sel5F C d₀ lo hi u₀ u v).1 hij).2⟩
    _ = u₀ * (freeRows F).card := by rw [sum_const, smul_eq_mul, mul_comm]

end Thm7

end

end SelectiveLookup
